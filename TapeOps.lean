import Core
import Closure
import PolyHierarchy
import OracleCollapse

/-!
# TapeOps —— 多項式階層（L2）之真實圖靈機讀帶重排與 `PHModel` 實例化

本檔完全不依賴外部庫，亦不修改 `Core.lean` 介面，直接證明 `PolyHierarchy.PHModel`
所需的兩個構造，並由 `P = NP` 無介面推出 `PH` 坍塌至 `P`：

1. §1 `blankY_proof`：「忽略空白 certificate 帶」的純有限控制過濾器，直接給出
   `InP2R R → InP (fun x => R x [])`。
2. §2 `simWorkProg`：將任意多帶驗證機（兩條唯讀帶 `x, y` ＋一條雙向工作帶 `w`）
   忠實模擬至工作帶內分區格式的通用有限控制模擬器。
3. §3 `L_pad` 與 `verPadProg`：透過無歧義 `padEnc` 與 `simWorkProg` 證出 `InP2R S → InNP (L_pad S)`。
4. §4 `polyPadProg`、`evalPadProg` 與 `ph_collapse_of_pvsNP`：先於工作帶構造多項式次數
   `B = polyB c k (|x| + |y|)` 與 `padEnc x y B`，再執行由 `P = NP` 取得之確定性判定器，
   無條件實例化 `phModelOfPvsNP` 並證出 `P = NP ⟹ ∀ k R, InPHs k R → InP (fun x => R x [])`。
-/

namespace PNPFrontier

-- ─────────────────── 0. 通用基礎與 RunsIn 轉 Core.run ───────────────────

theorem RunsIn.to_run {p : Program} {lo hi n : Nat} {c₁ c₂ : Config}
    (h : RunsIn p lo hi n c₁ c₂) : run p n c₁ = c₂ := by
  induction h with
  | zero => rfl
  | @step m cstart cm cend tr _ _ hfm happly _ ih =>
      have h1 : run p 1 cstart = cm := by
        dsimp only [run, PNPFrontier.step]; rw [hfm]; exact happly
      rw [Nat.add_comm m 1, run_add, h1]
      exact ih

theorem firstMatch_none_forall_ne : ∀ (p : Program) (c : Config),
    (∀ t ∈ p, t.q ≠ c.q) → firstMatch p c = none
  | [], _, _ => rfl
  | tr :: rest, c, h => by
      have hne : tr.q ≠ c.q := h tr List.mem_cons_self
      have hen : enabled tr c = false := by simp [enabled, hne]
      rw [firstMatch_neg tr rest c hen]
      exact firstMatch_none_forall_ne rest c (fun t ht => h t (List.mem_cons_of_mem tr ht))

private theorem flatMap_map_const {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [List.flatMap_cons, List.map_append, ih]

private theorem nbL_flatMap {α : Type} (l : List α) (f : α → List Sym)
    (hf : ∀ a, nbL (f a)) : nbL (l.flatMap f) := by
  induction l with
  | nil => exact nbL_nil
  | cons a r ih =>
      simp only [List.flatMap_cons]
      exact nbL_append (hf a) ih

private theorem map_reverse_eq {α β : Type} (f : α → β) (l : List α) :
    (l.map f).reverse = l.reverse.map f :=
  List.map_reverse.symm

-- ═══════════════════ 1. blankY_proof：忽略空白 Y 帶 ═══════════════════

def blankYProg : Program → Program
  | [] => []
  | tr :: rest =>
      if optMatch tr.b none then
        { tr with b := none, my := false } :: blankYProg rest
      else
        blankYProg rest

def BlankTape (t : Tape) : Prop := t.cur = none ∧ t.right = []

def BlankYSim (c c0 : Config) : Prop :=
  c.q = c0.q ∧ c.x = c0.x ∧ c.w = c0.w ∧ BlankTape c0.y

private theorem rightMove_blankTape {t : Tape} (ht : BlankTape t) : BlankTape (rightMove t) := by
  rcases ht with ⟨hc, hr⟩
  simp [BlankTape, rightMove, hr, hd]

private theorem enabled_blankY {tr : Trans} {c c0 : Config} (hsim : BlankYSim c c0) :
    (if optMatch tr.b none then enabled { tr with b := none, my := false } c else false) =
      enabled tr c0 := by
  rcases hsim with ⟨hq, hx, hw, hc0, _⟩
  cases hb_match : tr.b with
  | none =>
      simp [enabled, optMatch, hq, hx, hw, hc0, hb_match]
  | some s =>
      cases s with
      | none => simp [enabled, optMatch, hq, hx, hw, hc0, hb_match]
      | some _ => simp [enabled, optMatch, hc0, hb_match]

private theorem firstMatch_blankYProg :
    ∀ (p : Program) (c c0 : Config), BlankYSim c c0 →
      firstMatch (blankYProg p) c = (firstMatch p c0).map (fun tr => { tr with b := none, my := false })
  | [], _, _, _ => rfl
  | tr :: rest, c, c0, hsim => by
      simp only [blankYProg]
      have he := enabled_blankY (tr := tr) hsim
      cases hb : optMatch tr.b none with
      | true =>
          rw [hb] at he
          simp only [ite_true]
          cases he1 : enabled { tr with b := none, my := false } c with
          | true =>
              rw [he1] at he
              rw [firstMatch_pos _ _ _ he1, firstMatch_pos _ _ _ he.symm]
              rfl
          | false =>
              rw [he1] at he
              rw [firstMatch_neg _ _ _ he1, firstMatch_neg _ _ _ he.symm]
              exact firstMatch_blankYProg rest c c0 hsim
      | false =>
          rw [hb] at he
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [firstMatch_neg _ _ _ he.symm]
          exact firstMatch_blankYProg rest c c0 hsim

private theorem step_blankYProg (p : Program) {c c0 : Config} (hsim : BlankYSim c c0) :
    BlankYSim (step (blankYProg p) c) (step p c0) := by
  have hfm := firstMatch_blankYProg p c c0 hsim
  cases h0 : firstMatch p c0 with
  | none =>
      simp only [step, hfm, h0, Option.map_none]
      exact hsim
  | some tr =>
      simp only [step, hfm, h0, Option.map_some]
      rcases hsim with ⟨hq, hx, hw, hy⟩
      refine ⟨rfl, ?_, ?_, ?_⟩
      · cases hmx : tr.mx <;> simp [applyTrans, hx, hmx]
      · simp [applyTrans, hw]
      · cases hmy : tr.my <;> simp [applyTrans, hy, hmy, rightMove_blankTape]

private theorem run_blankYProg (p : Program) (t : Nat) (x y : List Bool) :
    BlankYSim (run (blankYProg p) t (initConfig x y)) (run p t (initConfig x [])) := by
  induction t with
  | zero =>
      refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      rw [run, run]
      exact step_blankYProg p ih

theorem blankY_proof : ∀ (R : Rel), InP2R R →
    ∃ (p : Program) (T : Nat → Nat), Poly T ∧ DecidesOn p (fun x => R x []) T := by
  intro R ⟨p, T, hT, hdec⟩
  obtain ⟨c, k, hck⟩ := hT
  refine ⟨blankYProg p, polyB c k, poly_polyB c k, ?_⟩
  intro x y
  have h0 := hdec x []
  have hle : T (x.length + ([] : List Bool).length) ≤ polyB c k (x.length + y.length) := by
    have h1 := hck (x.length + ([] : List Bool).length)
    have hpow : x.length ^ k ≤ (x.length + y.length) ^ k :=
      Nat.pow_le_pow_left (Nat.le_add_right _ _) k
    simp only [List.length_nil, Nat.add_zero] at h1
    simp only [polyB]
    exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) c)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hsim0 := run_blankYProg p (T (x.length + ([] : List Bool).length)) x y
  have hhalted_t : Halted (blankYProg p)
      (run (blankYProg p) (T (x.length + ([] : List Bool).length)) (initConfig x y)) := by
    have hfm := firstMatch_blankYProg p _ _ hsim0
    show firstMatch (blankYProg p) _ = none
    rw [hfm]
    have hp_none : firstMatch p (run p (T (x.length + ([] : List Bool).length)) (initConfig x [])) = none := h0.1
    rw [hp_none]
    rfl
  have hcong := run_cong_of_halted hhalted_t d
  refine ⟨?_, ?_⟩
  · show Halted (blankYProg p) (run (blankYProg p) (polyB c k (x.length + y.length)) (initConfig x y))
    rw [hd, hcong]
    exact hhalted_t
  · rw [hd, hcong, hsim0.1]
    exact h0.2

-- ═══════════════════ 2. 通用工作帶模擬器 `simWorkProg` ═══════════════════

def encSym : Sym → List Sym
  | none => [some false, some false]
  | some false => [some false, some true]
  | some true => [some true, some false]

def encSymR (s : Sym) : List Sym := (encSym s).reverse

theorem encSym_len (s : Sym) : (encSym s).length = 2 := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem encSymR_len (s : Sym) : (encSymR s).length = 2 := by
  simp [encSymR, encSym_len]

theorem nbL_encSym (s : Sym) : nbL (encSym s) := by
  cases s with
  | none => simp [encSym, nbL]
  | some b => cases b <;> simp [encSym, nbL]

theorem nbL_encSymR (s : Sym) : nbL (encSymR s) :=
  nbL_reverse (nbL_encSym s)

def encWL (ls : List Sym) : List Sym := ls.flatMap encSymR
def encWR (c : Sym) (rs : List Sym) : List Sym := encSym c ++ rs.flatMap encSym

theorem nbL_encWL (ls : List Sym) : nbL (encWL ls) :=
  nbL_flatMap ls encSymR nbL_encSymR

theorem encWL_len (ls : List Sym) : (encWL ls).length = 2 * ls.length := by
  induction ls with
  | nil => simp [encWL]
  | cons s r ih =>
      simp only [encWL] at ih
      simp only [encWL, List.flatMap_cons, List.length_append, encSymR_len, ih, List.length_cons]
      omega

theorem nbL_encWR (c : Sym) (rs : List Sym) : nbL (encWR c rs) :=
  nbL_append (nbL_encSym c) (nbL_flatMap rs encSym nbL_encSym)

theorem encWR_len (c : Sym) (rs : List Sym) : (encWR c rs).length = 2 + 2 * rs.length := by
  have hrs : (rs.flatMap encSym).length = 2 * rs.length := by
    induction rs with
    | nil => rfl
    | cons s r ih =>
        simp only [List.flatMap_cons, List.length_append, encSym_len, ih, List.length_cons]
        omega
  simp [encWR, encSym_len, hrs]

def encRO (done : Nat) (rem : List Bool) : List Sym :=
  repS (2 * done) (some false) ++ rem.flatMap (fun b => [some true, some b])

theorem nbL_encRO (done : Nat) (rem : List Bool) : nbL (encRO done rem) :=
  nbL_append (nbL_repS (by simp)) (nbL_flatMap rem _ (fun b => by simp [nbL]))

theorem encRO_len (done : Nat) (rem : List Bool) :
    (encRO done rem).length = 2 * (done + rem.length) := by
  have hrem : (rem.flatMap (fun b => [some true, some b])).length = 2 * rem.length := by
    induction rem with
    | nil => rfl
    | cons b r ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
        simp; omega
  simp [encRO, repS_length, hrem]; omega

theorem encRO_succ (done : Nat) (_b : Bool) (r : List Bool) :
    repS (2 * done) (some false) ++ some false :: some false :: r.flatMap (fun x => [some true, some x]) =
      encRO (done + 1) r := by
  simp only [encRO, show 2 * (done + 1) = 2 * done + 2 by omega, repS_add, List.append_assoc]
  rfl

def simTapeWL (G : List Sym) (xDone yDone : Nat) (xRem yRem : List Bool) (ws : Tape) : List Sym :=
  encWL ws.left ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G

-- ── 通用輔助：`symOfIdx` / `idxOfSym` 與 `skip_ne` ─────────────────────

def symOfIdx : Nat → Sym
  | 0 => none
  | 1 => some false
  | _ => some true

def idxOfSym : Sym → Nat
  | none => 0
  | some false => 1
  | some true => 2

theorem symOfIdx_idxOfSym (s : Sym) : symOfIdx (idxOfSym s) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

private theorem fm_ne {tr : Trans} {rest : Program} {c : Config} (h : tr.q ≠ c.q) :
    firstMatch (tr :: rest) c = firstMatch rest c :=
  firstMatch_neg tr rest c (enabled_false_q (fun hh => h hh.symm))

local macro "skip_ne" : tactic =>
  `(tactic| repeat (rw [fm_ne]; rotate_left; { simp only [idxOfSym, tG_q, mT_q, wcfg_q]; try dsimp; omega }))

local macro "fm_neq" : tactic =>
  `(tactic| rw [firstMatch_neg _ _ _ (by simp [mT, tG, wcfg, enabled, optMatch, hd, encSym])])

-- ── 元件 A：寫入 W 格位 `writeWProg`（佔 `[b, b + 4)`，出口 `next`）────────

def writeWProg (b next : Nat) : Option Sym → Program
  | none => [mT b next none Move.N none]
  | some s =>
      let p := encSym s
      let s1 := hd p
      let s2 := hd p.tail
      [ mT b (b + 1) none Move.R none,
        mT (b + 1) (b + 2) none Move.R (some s1),
        mT (b + 2) (b + 3) none Move.L (some s2),
        mT (b + 3) next none Move.L none ]

theorem writeWProg_q_range (b next : Nat) (wd : Option Sym) :
    ∀ t ∈ writeWProg b next wd, b ≤ t.q ∧ t.q < b + 4 := by
  cases wd with
  | none =>
      intro t ht
      simp only [writeWProg, List.mem_singleton] at ht
      subst ht; simp [mT_q]
  | some s =>
      intro t ht
      simp only [writeWProg, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [mT_q] <;> omega

private theorem encSym_pair (s : Sym) : ∃ s1 s2, encSym s = [s1, s2] := by
  cases s with
  | none => exact ⟨_, _, rfl⟩
  | some b => cases b <;> exact ⟨_, _, rfl⟩

theorem writeWProg_run (b next : Nat) (wd : Option Sym) (xt yt : Tape) (wl wr : List Sym) (wc : Sym) :
    ∃ steps : Nat,
      steps ≤ 4 ∧
      RunsIn (writeWProg b next wd) b (b + 4) steps
        (wcfg b xt yt wl none (encSym wc ++ wr))
        (wcfg next xt yt wl none (encSym (match wd with | none => wc | some s => s) ++ wr)) := by
  cases wd with
  | none =>
      refine ⟨1, by omega, ?_⟩
      exact RunsIn.singleW (st := b) (xt := xt) (yt := yt) (wl := wl) (c0 := none) (wr := encSym wc ++ wr)
        (by omega) (by omega)
        (by simp [writeWProg, firstMatch, enabled, optMatch, mT, wcfg])
        (applyT_N (q := b) (q' := next) (d := none) (c0 := none) (xt := xt) (yt := yt) wl (encSym wc ++ wr))
  | some s =>
      refine ⟨4, by omega, ?_⟩
      rcases encSym_pair s with ⟨s1, s2, hs_eq⟩
      rcases encSym_pair wc with ⟨c1, c2, hc_eq⟩
      have h0 := RunsIn.singleW (sub := writeWProg b next (some s)) (lo := b) (hi := b + 4)
        (by omega) (by omega)
        (by simp [writeWProg, hs_eq, firstMatch, enabled, optMatch, mT, wcfg])
        (applyT_R (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) wl (c1 :: c2 :: wr))
      have h1 := RunsIn.singleW (sub := writeWProg b next (some s)) (lo := b) (hi := b + 4)
        (by omega) (by omega)
        (by unfold writeWProg; dsimp only; rw [hs_eq]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, List.tail, mT, wcfg, enabled, optMatch])]; simp [hd])
        (applyT_wR (q := b + 1) (q' := b + 2) (d := none) (b := s1) (c0 := c1) (xt := xt) (yt := yt) (none :: wl) (c2 :: wr))
      have h2 := RunsIn.singleW (sub := writeWProg b next (some s)) (lo := b) (hi := b + 4)
        (by omega) (by omega)
        (by unfold writeWProg; dsimp only; rw [hs_eq]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, List.tail, mT, wcfg, enabled, optMatch])]; simp [hd, List.tail])
        (applyT_Lw (q := b + 2) (q' := b + 3) (d := none) (b := s2) (c0 := c2) (xt := xt) (yt := yt) (s1 :: none :: wl) wr)
      have h3 := RunsIn.singleW (sub := writeWProg b next (some s)) (lo := b) (hi := b + 4)
        (by omega) (by omega)
        (by unfold writeWProg; dsimp only; rw [hs_eq]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b + 3) (q' := next) (d := none) (c0 := s1) (xt := xt) (yt := yt) (none :: wl) (s2 :: wr))
      simp only [hs_eq, hd, List.tail] at h1 h2 h3
      have hjoin := RunsIn.trans h0 (RunsIn.trans h1 (RunsIn.trans h2 h3))
      simpa [hs_eq, hc_eq, hd] using hjoin

-- ── 元件 B：移動 W 頭 `moveWProg` ──────────────────────────────────────────

/-! 為簡化結構，`moveWProg` 使用一個小而全的 `shiftR2Prog`（僅用於左邊界 `ws.left = []` 向右推）：
    在 `(wl_prefix, none, p1 :: p2 :: rest ++ none :: wr)` 時，把 `(false, false)` 寫在左側並將所有
    `encWR` 整體右移 2 格。 -/

/-- `shiftR2PairProg s`：狀態 `s + 0, s + 1, s + 2` 儲存待寫的 2-cell 符號 `idx = 0,1,2`。
    在每輪開始（頭在舊 `c1` 上，距下一對左邊 `c2`）：
    - 若讀 `none`（已過 `encWR` 末尾）：寫入待寫之第 1 格 `p1` 並右移到 `s + 3 + idx`；
      該處寫 `p2` 並左移進 `back`（`s + 6`）掃回游標 `none`（遇 `none` 左移轉 `next`? 不，遇 `none` 原位不動即回到游標 `none`！）。
    - 若讀 `some false`：寫 `p1`，右移看 `c2`（`s + 9 + idx`）：
      - `some false` → 寫 `p2`，右移進 `s + 0`（新 `(p1,p2) = none`）
      - `some true` → 寫 `p2`，右移進 `s + 1`（新 `(p1,p2) = some false`）
    - 若讀 `some true`：寫 `p1`，右移看 `c2`（`s + 12 + idx`）：
      - `some false` → 寫 `p2`，右移進 `s + 2`（新 `(p1,p2) = some true`）。
    共佔 `[s, s + 15)`。 -/
def shiftR2Loop (s next : Nat) : Program :=
  [ -- idx = 0: writing encSym none = [F, F]
    mT s (s + 3) (some none) Move.R (some (some false)),
    mT s (s + 9) (some (some false)) Move.R (some (some false)),
    mT s (s + 12) (some (some true)) Move.R (some (some false)),
    -- idx = 1: writing encSym (some false) = [F, T]
    mT (s + 1) (s + 4) (some none) Move.R (some (some false)),
    mT (s + 1) (s + 10) (some (some false)) Move.R (some (some false)),
    mT (s + 1) (s + 13) (some (some true)) Move.R (some (some false)),
    -- idx = 2: writing encSym (some true) = [T, F]
    mT (s + 2) (s + 5) (some none) Move.R (some (some true)),
    mT (s + 2) (s + 11) (some (some false)) Move.R (some (some true)),
    mT (s + 2) (s + 14) (some (some true)) Move.R (some (some true)),
    -- write p2 at end & go to back (s + 6)
    mT (s + 3) (s + 6) none Move.L (some (some false)),
    mT (s + 4) (s + 6) none Move.L (some (some true)),
    mT (s + 5) (s + 6) none Move.L (some (some false)),
    -- back (s + 6): scan left over non-none until cursor none
    mT (s + 6) (s + 6) (some (some false)) Move.L none,
    mT (s + 6) (s + 6) (some (some true)) Move.L none,
    mT (s + 6) next (some none) Move.N none,
    -- mid after c1 = F (s + 9 + idx): read c2 and write p2
    mT (s + 9) s (some (some false)) Move.R (some (some false)),
    mT (s + 9) (s + 1) (some (some true)) Move.R (some (some false)),
    mT (s + 10) s (some (some false)) Move.R (some (some true)),
    mT (s + 10) (s + 1) (some (some true)) Move.R (some (some true)),
    mT (s + 11) s (some (some false)) Move.R (some (some false)),
    mT (s + 11) (s + 1) (some (some true)) Move.R (some (some false)),
    -- mid after c1 = T (s + 12 + idx): c2 must be F -> next idx = 2
    mT (s + 12) (s + 2) (some (some false)) Move.R (some (some false)),
    mT (s + 13) (s + 2) (some (some false)) Move.R (some (some true)),
    mT (s + 14) (s + 2) (some (some false)) Move.R (some (some false)) ]

theorem shiftR2Loop_q_range (s next : Nat) :
    ∀ t ∈ shiftR2Loop s next, s ≤ t.q ∧ t.q < s + 15 := by
  intro t ht
  simp only [shiftR2Loop, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mT_q] <;> omega

private theorem shiftR2_step_pair {s next : Nat} (pending curSym : Sym)
    (xt yt : Tape) (wl rest : List Sym) :
    RunsIn (shiftR2Loop s next) s (s + 15) 2
      (wcfg (s + idxOfSym pending) xt yt wl (hd (encSym curSym)) ((encSym curSym).tail ++ rest))
      (wcfg (s + idxOfSym curSym) xt yt ((encSym pending).reverse ++ wl) (hd rest) rest.tail) := by
  cases pending with
  | none =>
      cases curSym with
      | none =>
          have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
            (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := s) (q' := s + 9) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) wl (some false :: rest))
          have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
            (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := s + 9) (q' := s) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) (some false :: wl) rest)
          simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
      | some b =>
          cases b with
          | false =>
              have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s) (q' := s + 9) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) wl (some true :: rest))
              have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s + 9) (q' := s + 1) (d := some (some true)) (b := some false) (c0 := some true) (xt := xt) (yt := yt) (some false :: wl) rest)
              simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
          | true =>
              have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s) (q' := s + 12) (d := some (some true)) (b := some false) (c0 := some true) (xt := xt) (yt := yt) wl (some false :: rest))
              have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s + 12) (q' := s + 2) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) (some false :: wl) rest)
              simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
  | some bp =>
      cases bp with
      | false =>
          cases curSym with
          | none =>
              have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s + 1) (q' := s + 10) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) wl (some false :: rest))
              have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s + 10) (q' := s) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt) (some false :: wl) rest)
              simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
          | some b =>
              cases b with
              | false =>
                  have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 1) (q' := s + 10) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) wl (some true :: rest))
                  have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 10) (q' := s + 1) (d := some (some true)) (b := some true) (c0 := some true) (xt := xt) (yt := yt) (some false :: wl) rest)
                  simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
              | true =>
                  have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 1) (q' := s + 13) (d := some (some true)) (b := some false) (c0 := some true) (xt := xt) (yt := yt) wl (some false :: rest))
                  have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 13) (q' := s + 2) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt) (some false :: wl) rest)
                  simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
      | true =>
          cases curSym with
          | none =>
              have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s + 2) (q' := s + 11) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt) wl (some false :: rest))
              have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                (applyT_wR (q := s + 11) (q' := s) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) (some true :: wl) rest)
              simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
          | some b =>
              cases b with
              | false =>
                  have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 2) (q' := s + 11) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt) wl (some true :: rest))
                  have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 11) (q' := s + 1) (d := some (some true)) (b := some false) (c0 := some true) (xt := xt) (yt := yt) (some true :: wl) rest)
                  simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2
              | true =>
                  have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 2) (q' := s + 14) (d := some (some true)) (b := some true) (c0 := some true) (xt := xt) (yt := yt) wl (some false :: rest))
                  have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
                    (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
                    (applyT_wR (q := s + 14) (q' := s + 2) (d := some (some false)) (b := some false) (c0 := some false) (xt := xt) (yt := yt) (some true :: wl) rest)
                  simpa [idxOfSym, encSym, hd] using RunsIn.trans h1 h2

private theorem shiftR2_back_run {s next : Nat} (A : List Sym) (hA : nbL A)
    (xt yt : Tape) (wl_in wl wr : List Sym) (c0 : Sym) (hcw : c0 :: wl_in = A ++ none :: wl) :
    RunsIn (shiftR2Loop s next) s (s + 15) (A.length + 1)
      (wcfg (s + 6) xt yt wl_in c0 wr)
      (wcfg next xt yt wl none (A.reverse ++ wr)) := by
  have hfmF : ∀ x y l r, firstMatch (shiftR2Loop s next) (wcfg (s + 6) x y l (some false) r) =
      some (mT (s + 6) (s + 6) (some (some false)) Move.L none) := by
    intro x y l r; unfold shiftR2Loop; skip_ne; exact firstMatch_pos _ _ _ (enT_false _ _)
  have hfmT : ∀ x y l r, firstMatch (shiftR2Loop s next) (wcfg (s + 6) x y l (some true) r) =
      some (mT (s + 6) (s + 6) (some (some true)) Move.L none) := by
    intro x y l r; unfold shiftR2Loop; skip_ne
    rw [firstMatch_neg _ _ _ (enT_false_no _ _), firstMatch_pos _ _ _ (enT_true _ _)]
  have hscan := sub_scanL_eq (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (s := s + 6)
    (by omega) (by omega) hfmT hfmF A hA xt yt wl_in wr c0 none wl hcw
  have h0 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
    (by
      unfold shiftR2Loop; skip_ne
      rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_neg _ _ _ (enT_true_nil _ _),
        firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    (applyT_N (q := s + 6) (q' := next) (d := some none) (c0 := none) (xt := xt) (yt := yt) wl (A.reverse ++ wr))
  exact RunsIn.trans hscan h0

private theorem shiftR2_end_step {s next : Nat} (pending : Sym)
    (xt yt : Tape) (wl wr : List Sym) (hwr : blL wr) :
    ∃ p1 p2 : Sym, encSym pending = [p1, p2] ∧ p1 ≠ none ∧
      RunsIn (shiftR2Loop s next) s (s + 15) 2
        (wcfg (s + idxOfSym pending) xt yt wl none wr)
        (wcfg (s + 6) xt yt wl p1 (p2 :: wr.tail)) := by
  have hhd0 : hd wr = none := blL_hd hwr
  cases pending with
  | none =>
      refine ⟨some false, some false, rfl, by simp, ?_⟩
      have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
        (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
        (applyT_wR (q := s) (q' := s + 3) (d := some none) (b := some false) (c0 := none) (xt := xt) (yt := yt) wl wr)
      have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
        (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_Lw (q := s + 3) (q' := s + 6) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt) (some false :: wl) wr.tail)
      rw [hhd0] at h1
      simpa [idxOfSym, hd] using RunsIn.trans h1 h2
  | some b =>
      cases b with
      | false =>
          refine ⟨some false, some true, rfl, by simp, ?_⟩
          have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
            (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := s + 1) (q' := s + 4) (d := some none) (b := some false) (c0 := none) (xt := xt) (yt := yt) wl wr)
          have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
            (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := s + 4) (q' := s + 6) (d := none) (b := some true) (c0 := none) (xt := xt) (yt := yt) (some false :: wl) wr.tail)
          rw [hhd0] at h1
          simpa [idxOfSym, hd] using RunsIn.trans h1 h2
      | true =>
          refine ⟨some true, some false, rfl, by simp, ?_⟩
          have h1 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
            (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [idxOfSym, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := s + 2) (q' := s + 5) (d := some none) (b := some true) (c0 := none) (xt := xt) (yt := yt) wl wr)
          have h2 := RunsIn.singleW (sub := shiftR2Loop s next) (lo := s) (hi := s + 15) (by omega) (by omega)
            (by unfold shiftR2Loop; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := s + 5) (q' := s + 6) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt) (some true :: wl) wr.tail)
          rw [hhd0] at h1
          simpa [idxOfSym, hd] using RunsIn.trans h1 h2

theorem shiftR2Loop_run (s next : Nat) :
    ∀ (pending : Sym) (rs : List Sym) (xt yt : Tape) (acc wl wr : List Sym),
      nbL acc → blL wr →
      RunsIn (shiftR2Loop s next) s (s + 15) (4 * rs.length + acc.length + 4)
        (wcfg (s + idxOfSym pending) xt yt (acc ++ none :: wl)
          (hd (rs.flatMap encSym ++ wr)) ((rs.flatMap encSym ++ wr).tail))
        (wcfg next xt yt wl none (acc.reverse ++ encSym pending ++ rs.flatMap encSym ++ wr.tail.tail)) := by
  intro pending rs
  induction rs generalizing pending with
  | nil =>
      intro xt yt acc wl wr hacc hwr
      simp only [List.flatMap_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
      have hhd0 : hd wr = none := blL_hd hwr
      obtain ⟨p1, p2, hp_eq, hp1_ne, hend⟩ :=
        shiftR2_end_step pending xt yt (acc ++ none :: wl) wr.tail (blL_tail hwr)
      have hback := shiftR2_back_run (s := s) (next := next) (p1 :: acc) (nbL_cons hp1_ne acc hacc)
        xt yt (acc ++ none :: wl) wl (p2 :: wr.tail.tail) p1 rfl
      have htot := RunsIn.trans hend hback
      rw [hhd0]
      have hstep : 2 + ((p1 :: acc).length + 1) = acc.length + 4 := by
        simp only [List.length_cons]; omega
      rw [hstep] at htot
      refine RunsIn.cast rfl ?_ htot
      rw [hp_eq]
      simp [List.reverse_cons, List.append_assoc]
  | cons a r ih =>
      intro xt yt acc wl wr hacc hwr
      have ha_ne : encSym a ≠ [] := by
        cases a with
        | none => simp [encSym]
        | some b => cases b <;> simp [encSym]
      have hdec : hd (encSym a ++ (r.flatMap encSym ++ wr)) = hd (encSym a) ∧
          (encSym a ++ (r.flatMap encSym ++ wr)).tail = (encSym a).tail ++ (r.flatMap encSym ++ wr) := by
        cases hlst : encSym a with
        | nil => exact absurd hlst ha_ne
        | cons u us => simp [hd]
      have hstep2 := shiftR2_step_pair (s := s) (next := next) pending a xt yt (acc ++ none :: wl) (r.flatMap encSym ++ wr)
      have hacc' : nbL ((encSym pending).reverse ++ acc) := nbL_append (nbL_reverse (nbL_encSym pending)) hacc
      have hrest := ih a xt yt ((encSym pending).reverse ++ acc) wl wr hacc' hwr
      have htot := RunsIn.trans_eq hstep2 (by simp [List.append_assoc]) hrest
      have hsteps : 2 + (4 * r.length + ((encSym pending).reverse ++ acc).length + 4) =
          4 * (a :: r).length + acc.length + 4 := by
        simp [encSym_len]; omega
      rw [hsteps] at htot
      refine RunsIn.cast ?_ ?_ htot
      · simp only [List.flatMap_cons, List.append_assoc]
        rw [hdec.1, hdec.2]
      · simp [List.reverse_append, List.append_assoc]

def moveWProg (b next : Nat) : Move → Program
  | Move.N => [mT b next none Move.N none]
  | Move.R =>
      [ mT b (b + 1) none Move.R none,
        mT (b + 1) (b + 2) (some (some false)) Move.R none,
        mT (b + 1) (b + 3) (some (some true)) Move.R none,
        mT (b + 2) (b + 4) (some (some false)) Move.L (some none),
        mT (b + 2) (b + 5) (some (some true)) Move.L (some none),
        mT (b + 3) (b + 6) (some (some false)) Move.L (some none),
        mT (b + 4) (b + 7) none Move.L (some (some false)),
        mT (b + 5) (b + 7) none Move.L (some (some true)),
        mT (b + 6) (b + 8) none Move.L (some (some false)),
        mT (b + 7) (b + 9) none Move.R (some (some false)),
        mT (b + 8) (b + 9) none Move.R (some (some true)),
        mT (b + 9) (b + 10) none Move.R none,
        mT (b + 10) (b + 11) none Move.R none,
        mT (b + 11) next (some (some false)) Move.L none,
        mT (b + 11) next (some (some true)) Move.L none,
        mT (b + 11) (b + 12) (some none) Move.R (some (some false)),
        mT (b + 12) (b + 13) none Move.L (some (some false)),
        mT (b + 13) next none Move.L none ]
  | Move.L =>
      [ mT b (b + 1) none Move.L none,
        mT (b + 1) (b + 2) (some (some false)) Move.L none,
        mT (b + 1) (b + 3) (some (some true)) Move.L none,
        mT (b + 1) (b + 9) (some none) Move.R none,
        mT (b + 2) (b + 4) (some (some false)) Move.R (some none),
        mT (b + 2) (b + 5) (some (some true)) Move.R (some none),
        mT (b + 3) (b + 6) (some (some false)) Move.R (some none),
        mT (b + 4) (b + 7) none Move.R (some (some false)),
        mT (b + 5) (b + 7) none Move.R (some (some true)),
        mT (b + 6) (b + 8) none Move.R (some (some false)),
        mT (b + 7) (b + 25) none Move.L (some (some false)),
        mT (b + 8) (b + 25) none Move.L (some (some true)),
        mT (b + 9) (b + 10) none Move.R none ] ++
        shiftR2Loop (b + 10) next ++
        [mT (b + 25) next none Move.L none]

theorem moveWProg_q_range (b next : Nat) (mw : Move) :
    ∀ t ∈ moveWProg b next mw, b ≤ t.q ∧ t.q < b + 26 := by
  intro t ht
  cases mw with
  | N =>
      simp only [moveWProg, List.mem_singleton] at ht
      subst ht; simp [mT_q]
  | R =>
      simp only [moveWProg, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mT_q] <;> omega
  | L =>
      simp only [moveWProg, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with (ht1 | ht2) | ht3
      · rcases ht1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> (simp [mT_q]; try omega)
      · have hq := shiftR2Loop_q_range (b + 10) next t ht2
        omega
      · subst ht3; simp [mT_q]

private theorem encSym_first_hd_tail (s : Sym) (rest : List Sym) :
    hd (encSym s ++ rest) = hd (encSym s) ∧
    (encSym s ++ rest).tail = (encSym s).tail ++ rest := by
  cases s with
  | none => constructor <;> rfl
  | some b => cases b <;> constructor <;> rfl

private theorem moveR_prefix_6 (b next : Nat) (s : Sym) (xt yt : Tape) (wl R : List Sym) :
    RunsIn (moveWProg b next Move.R) b (b + 26) 6
      (wcfg b xt yt wl none (encSym s ++ R))
      (wcfg (b + 10) xt yt (encSymR s ++ wl) none R) := by
  have h1 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
    (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    (applyT_R (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) wl (encSym s ++ R))
  cases s with
  | none =>
      have h2 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_R (q := b + 1) (q' := b + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (some false :: R))
      have h3 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_Lw (q := b + 2) (q' := b + 4) (d := some (some false)) (b := none) (c0 := some false) (xt := xt) (yt := yt) (some false :: none :: wl) R)
      have h4 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_Lw (q := b + 4) (q' := b + 7) (d := none) (b := some false) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (none :: R))
      have h5 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_wR (q := b + 7) (q' := b + 9) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt) wl (some false :: none :: R))
      have h6 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_R (q := b + 9) (q' := b + 10) (d := none) (c0 := some false) (xt := xt) (yt := yt) (some false :: wl) (none :: R))
      simpa [encSym, encSymR, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))
  | some bw =>
      cases bw with
      | false =>
          have h2 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 1) (q' := b + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (some true :: R))
          have h3 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 2) (q' := b + 5) (d := some (some true)) (b := none) (c0 := some true) (xt := xt) (yt := yt) (some false :: none :: wl) R)
          have h4 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 5) (q' := b + 7) (d := none) (b := some true) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (none :: R))
          have h5 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 7) (q' := b + 9) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt) wl (some true :: none :: R))
          have h6 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 9) (q' := b + 10) (d := none) (c0 := some true) (xt := xt) (yt := yt) (some false :: wl) (none :: R))
          simpa [encSym, encSymR, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))
      | true =>
          have h2 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 1) (q' := b + 3) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt) (none :: wl) (some false :: R))
          have h3 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 3) (q' := b + 6) (d := some (some false)) (b := none) (c0 := some false) (xt := xt) (yt := yt) (some true :: none :: wl) R)
          have h4 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 6) (q' := b + 8) (d := none) (b := some false) (c0 := some true) (xt := xt) (yt := yt) (none :: wl) (none :: R))
          have h5 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 8) (q' := b + 9) (d := none) (b := some true) (c0 := none) (xt := xt) (yt := yt) wl (some false :: none :: R))
          have h6 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 9) (q' := b + 10) (d := none) (c0 := some false) (xt := xt) (yt := yt) (some true :: wl) (none :: R))
          simpa [encSym, encSymR, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))

private theorem moveL_step_6 (b next : Nat) (s : Sym) (xt yt : Tape) (wl R : List Sym) :
    RunsIn (moveWProg b next Move.L) b (b + 26) 6
      (wcfg b xt yt (encSymR s ++ wl) none R)
      (wcfg next xt yt wl none (encSym s ++ R)) := by
  cases s with
  | none =>
      have h1 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) (some false :: some false :: wl) R)
      have h2 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b + 1) (q' := b + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) (some false :: wl) (none :: R))
      have h3 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_wR (q := b + 2) (q' := b + 4) (d := some (some false)) (b := none) (c0 := some false) (xt := xt) (yt := yt) wl (some false :: none :: R))
      have h4 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_wR (q := b + 4) (q' := b + 7) (d := none) (b := some false) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (none :: R))
      have h5 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_Lw (q := b + 7) (q' := b + 25) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt) (some false :: none :: wl) R)
      have h6 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
        (by unfold moveWProg shiftR2Loop; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b + 25) (q' := next) (d := none) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (some false :: R))
      simpa [encSym, encSymR, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))
  | some bw =>
      cases bw with
      | false =>
          have h1 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) (some true :: some false :: wl) R)
          have h2 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 1) (q' := b + 3) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt) (some false :: wl) (none :: R))
          have h3 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 3) (q' := b + 6) (d := some (some false)) (b := none) (c0 := some false) (xt := xt) (yt := yt) wl (some true :: none :: R))
          have h4 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 6) (q' := b + 8) (d := none) (b := some false) (c0 := some true) (xt := xt) (yt := yt) (none :: wl) (none :: R))
          have h5 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 8) (q' := b + 25) (d := none) (b := some true) (c0 := none) (xt := xt) (yt := yt) (some false :: none :: wl) R)
          have h6 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg shiftR2Loop; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 25) (q' := next) (d := none) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (some true :: R))
          simpa [encSym, encSymR, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))
      | true =>
          have h1 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) (some false :: some true :: wl) R)
          have h2 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 1) (q' := b + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) (some true :: wl) (none :: R))
          have h3 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 2) (q' := b + 5) (d := some (some true)) (b := none) (c0 := some true) (xt := xt) (yt := yt) wl (some false :: none :: R))
          have h4 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 5) (q' := b + 7) (d := none) (b := some true) (c0 := some false) (xt := xt) (yt := yt) (none :: wl) (none :: R))
          have h5 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 7) (q' := b + 25) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt) (some true :: none :: wl) R)
          have h6 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg shiftR2Loop; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 25) (q' := next) (d := none) (c0 := some true) (xt := xt) (yt := yt) (none :: wl) (some false :: R))
          simpa [encSym, encSymR, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))

theorem moveWProg_run (b next : Nat) (mw : Move) (xt yt : Tape)
    (ws : Tape) (wl wr : List Sym) (hwr : blL wr) :
    ∃ steps wr',
      blL wr' ∧
      steps ≤ 4 * ws.right.length + 14 ∧
      RunsIn (moveWProg b next mw) b (b + 26) steps
        (wcfg b xt yt (encWL ws.left ++ none :: wl) none (encWR ws.cur ws.right ++ wr))
        (wcfg next xt yt (encWL (moveTape mw ws).left ++ none :: wl) none
          (encWR (moveTape mw ws).cur (moveTape mw ws).right ++ wr')) := by
  cases mw with
  | N =>
      refine ⟨1, wr, hwr, by omega, ?_⟩
      exact RunsIn.singleW (by omega) (by omega)
        (by simp [moveWProg, firstMatch, enabled, optMatch, mT, wcfg])
        (applyT_N (q := b) (q' := next) (d := none) (c0 := none) (xt := xt) (yt := yt) _ _)
  | R =>
      have hpre := moveR_prefix_6 b next ws.cur xt yt (encWL ws.left ++ none :: wl) (ws.right.flatMap encSym ++ wr)
      cases hwr_list : ws.right with
      | nil =>
          have hhd0 : hd wr = none := blL_hd hwr
          have hhd1 : hd wr.tail = none := blL_hd (blL_tail hwr)
          have hs1 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 10) (q' := b + 11) (d := none) (c0 := none) (xt := xt) (yt := yt) (encSymR ws.cur ++ encWL ws.left ++ none :: wl) wr)
          have hs2 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by
              unfold moveWProg; dsimp only; skip_ne
              fm_neq; fm_neq
              rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 11) (q' := b + 12) (d := some none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
              (none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl) wr.tail)
          have hs3 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_Lw (q := b + 12) (q' := b + 13) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
              (some false :: none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl) wr.tail.tail)
          have hs4 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 13) (q' := next) (d := none) (c0 := some false) (xt := xt) (yt := yt)
              (none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl) (some false :: wr.tail.tail))
          rw [hhd0] at hs1
          rw [hhd1] at hs2
          have htail : RunsIn (moveWProg b next Move.R) b (b + 26) 4
              (wcfg (b + 10) xt yt (encSymR ws.cur ++ encWL ws.left ++ none :: wl) none wr)
              (wcfg next xt yt (encSymR ws.cur ++ encWL ws.left ++ none :: wl) none
                (encSym none ++ wr.tail.tail)) := by
            simpa [encSym, hd] using RunsIn.trans hs1 (RunsIn.trans hs2 (RunsIn.trans hs3 hs4))
          refine ⟨10, wr.tail.tail, blL_tail (blL_tail hwr), by omega, ?_⟩
          have htot := RunsIn.trans_eq hpre (by simp [hwr_list]) htail
          simpa [moveTape, rightMove, encWL, encWR, List.flatMap_cons, hwr_list, hd, List.append_assoc] using htot
      | cons r0 rs' =>
          have hs1 := RunsIn.singleW (sub := moveWProg b next Move.R) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 10) (q' := b + 11) (d := none) (c0 := none) (xt := xt) (yt := yt)
              (encSymR ws.cur ++ encWL ws.left ++ none :: wl)
              (encSym r0 ++ rs'.flatMap encSym ++ wr))
          have hs2 : RunsIn (moveWProg b next Move.R) b (b + 26) 1
              (wcfg (b + 11) xt yt (none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl)
                (hd (encSym r0 ++ rs'.flatMap encSym ++ wr))
                (encSym r0 ++ rs'.flatMap encSym ++ wr).tail)
              (wcfg next xt yt (encSymR ws.cur ++ encWL ws.left ++ none :: wl) none
                (encSym r0 ++ rs'.flatMap encSym ++ wr)) := by
            cases r0 with
            | none =>
                exact RunsIn.singleW (by omega) (by omega)
                  (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [encSym, hd, mT, wcfg, enabled, optMatch])])
                  (by simpa [encSym, hd] using (applyT_L (q := b + 11) (q' := next) (d := some (some false))
                    (c0 := some false) (xt := xt) (yt := yt) (none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl)
                    (some false :: rs'.flatMap encSym ++ wr)))
            | some b0 =>
                cases b0 with
                | false =>
                    exact RunsIn.singleW (by omega) (by omega)
                      (by unfold moveWProg; dsimp only; skip_ne; rw [firstMatch_pos _ _ _ (by simp [encSym, hd, mT, wcfg, enabled, optMatch])])
                      (by simpa [encSym, hd] using (applyT_L (q := b + 11) (q' := next) (d := some (some false))
                        (c0 := some false) (xt := xt) (yt := yt) (none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl)
                        (some true :: rs'.flatMap encSym ++ wr)))
                | true =>
                    exact RunsIn.singleW (by omega) (by omega)
                      (by unfold moveWProg; dsimp only; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [encSym, hd, mT, wcfg, enabled, optMatch])])
                      (by simpa [encSym, hd] using (applyT_L (q := b + 11) (q' := next) (d := some (some true))
                        (c0 := some true) (xt := xt) (yt := yt) (none :: encSymR ws.cur ++ encWL ws.left ++ none :: wl)
                        (some false :: rs'.flatMap encSym ++ wr)))
          refine ⟨8, wr, hwr, by omega, ?_⟩
          have htot := RunsIn.trans_eq hpre (by simp [hwr_list, List.flatMap_cons, List.append_assoc])
            (RunsIn.trans hs1 hs2)
          simpa [moveTape, rightMove, encWL, encWR, List.flatMap_cons, hwr_list, hd, List.append_assoc] using htot
  | L =>
      cases hwl_list : ws.left with
      | cons s0 ls' =>
          refine ⟨6, wr, hwr, by omega, ?_⟩
          have h6 := moveL_step_6 b next s0 xt yt (encWL ls' ++ none :: wl) (encWR ws.cur ws.right ++ wr)
          simpa [moveTape, leftMove, encWL, encWR, List.flatMap_cons, hwl_list, hd, List.append_assoc] using h6
      | nil =>
          have h1 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) (none :: wl) (encWR ws.cur ws.right ++ wr))
          have h2 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by
              unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne
              fm_neq; fm_neq
              rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 1) (q' := b + 9) (d := some none) (c0 := none) (xt := xt) (yt := yt) wl (none :: encWR ws.cur ws.right ++ wr))
          have h3 := RunsIn.singleW (sub := moveWProg b next Move.L) (lo := b) (hi := b + 26) (by omega) (by omega)
            (by unfold moveWProg; dsimp only; simp only [List.cons_append, List.nil_append]; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 9) (q' := b + 10) (d := none) (c0 := none) (xt := xt) (yt := yt) (none :: wl) (encWR ws.cur ws.right ++ wr))
          have hloop_raw := shiftR2Loop_run (b + 10) next none (ws.cur :: ws.right) xt yt [] (none :: wl) wr nbL_nil hwr
          have hloop : RunsIn (moveWProg b next Move.L) b (b + 26) (4 * (ws.cur :: ws.right).length + 4)
              (wcfg (b + 10) xt yt (none :: none :: wl)
                (hd (encWR ws.cur ws.right ++ wr)) ((encWR ws.cur ws.right ++ wr).tail))
              (wcfg next xt yt (none :: wl) none (encWR none (ws.cur :: ws.right) ++ wr.tail.tail)) := by
            have hem := RunsIn.embed (full := moveWProg b next Move.L)
              (p1 := [mT b (b + 1) none Move.L none, mT (b + 1) (b + 2) (some (some false)) Move.L none,
                mT (b + 1) (b + 3) (some (some true)) Move.L none, mT (b + 1) (b + 9) (some none) Move.R none,
                mT (b + 2) (b + 4) (some (some false)) Move.R (some none), mT (b + 2) (b + 5) (some (some true)) Move.R (some none),
                mT (b + 3) (b + 6) (some (some false)) Move.R (some none), mT (b + 4) (b + 7) none Move.R (some (some false)),
                mT (b + 5) (b + 7) none Move.R (some (some true)), mT (b + 6) (b + 8) none Move.R (some (some false)),
                mT (b + 7) (b + 25) none Move.L (some (some false)), mT (b + 8) (b + 25) none Move.L (some (some true)),
                mT (b + 9) (b + 10) none Move.R none])
              (sub := shiftR2Loop (b + 10) next) (p2 := [mT (b + 25) next none Move.L none])
              (lo := b + 10) (hi := b + 25) (lo' := b) (hi' := b + 26)
              (by simp [moveWProg])
              (fun u hu => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals (simp [mT_q]; try omega))
              (by omega) (by omega) hloop_raw
            simpa [idxOfSym, encWR, List.flatMap_cons, List.length_nil, List.reverse_nil, List.nil_append,
              List.append_assoc] using hem
          refine ⟨4 * ws.right.length + 11, wr.tail.tail, blL_tail (blL_tail hwr), by omega, ?_⟩
          have htot := RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 hloop))
          have hsteps : 1 + (1 + (1 + (4 * (ws.cur :: ws.right).length + 4))) = 4 * ws.right.length + 11 := by
            simp only [List.length_cons]; omega
          rw [hsteps] at htot
          simpa [moveTape, leftMove, encWL, hwl_list, hd] using htot

-- ── 通用模擬器輔助：`numStates`, `firstMatchSym`, `ROSim`, 微元件 C/D ─────

private theorem repS_reverse (n : Nat) (s : Sym) : (repS n s).reverse = repS n s := by
  induction n with
  | zero => rfl
  | succ k ih => simp [repS_succ, ih, repS_append_single]

private theorem nbL_roTail (r : List Bool) :
    nbL (r.flatMap (fun b => [some true, some b])) :=
  nbL_flatMap r _ (fun b => by simp [nbL])

private theorem encRO_split (d : Nat) (rem : List Bool) :
    encRO d rem = repS (2 * d) (some false) ++ rem.flatMap (fun b => [some true, some b]) := rfl

private theorem hd_cons_tail_append (A : List Sym) (l0 : Sym) (L : List Sym) :
    hd (A ++ l0 :: L) :: (A ++ l0 :: L).tail = A ++ l0 :: L := by
  cases A <;> rfl

def numStates (p : Program) : Nat :=
  p.foldl (fun acc tr => max acc (tr.q + 1)) 3

theorem numStates_pos (p : Program) : 3 ≤ numStates p := by
  unfold numStates
  have h : ∀ (l : Program) (a : Nat), a ≤ l.foldl (fun acc tr => max acc (tr.q + 1)) a := by
    intro l
    induction l with
    | nil => intro a; exact Nat.le_refl a
    | cons tr rest ih =>
        intro a
        exact Nat.le_trans (Nat.le_max_left a (tr.q + 1)) (ih _)
  exact h p 3

theorem q_lt_numStates {p : Program} {tr : Trans} (h : tr ∈ p) : tr.q < numStates p := by
  unfold numStates
  have hgen : ∀ (l : Program) (a : Nat),
      (∀ t ∈ l, t.q + 1 ≤ l.foldl (fun acc x => max acc (x.q + 1)) a) ∧
      a ≤ l.foldl (fun acc x => max acc (x.q + 1)) a := by
    intro l
    induction l with
    | nil => intro a; exact ⟨fun _ ht => (by cases ht), Nat.le_refl a⟩
    | cons u rest ih =>
        intro a
        obtain ⟨h1, h2⟩ := ih (max a (u.q + 1))
        refine ⟨fun t ht => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact Nat.le_trans (Nat.le_max_right _ _) h2
        · exact h1 t ht'
  exact (hgen p 3).1 tr h

def enabledSym (tr : Trans) (q : Nat) (a b d : Sym) : Bool :=
  tr.q == q && optMatch tr.a a && optMatch tr.b b && optMatch tr.d d

def firstMatchSym : Program → Nat → Sym → Sym → Sym → Option Trans
  | [], _, _, _, _ => none
  | tr :: rest, q, a, b, d =>
      match enabledSym tr q a b d with
      | true => some tr
      | false => firstMatchSym rest q a b d

theorem enabledSym_eq (tr : Trans) (c : Config) :
    enabledSym tr c.q c.x.cur c.y.cur c.w.cur = enabled tr c := rfl

theorem firstMatchSym_eq (p : Program) (c : Config) :
    firstMatchSym p c.q c.x.cur c.y.cur c.w.cur = firstMatch p c := by
  induction p with
  | nil => rfl
  | cons tr rest ih =>
      simp only [firstMatchSym, firstMatch, enabledSym_eq]
      cases enabled tr c <;> simp [ih]

def roCur : List Bool → Sym
  | [] => none
  | b :: _ => some b

def roAdv (d : Nat) : List Bool → Nat × List Bool
  | [] => (d, [])
  | _ :: r => (d + 1, r)

def ROSim (t : Tape) (_done : Nat) (rem : List Bool) : Prop :=
  t.cur = roCur rem ∧ t.right = rem.tail.map some

theorem roSim_ofStr (bs : List Bool) : ROSim (ofStr bs) 0 bs := by
  cases bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b r => exact ⟨rfl, rfl⟩

theorem roSim_rightMove {t : Tape} {done : Nat} {rem : List Bool} (h : ROSim t done rem) :
    ROSim (rightMove t) (roAdv done rem).1 (roAdv done rem).2 := by
  rcases h with ⟨hc, hr⟩
  cases rem with
  | nil =>
      simp only [roCur] at hc
      simp only [List.tail_nil, List.map_nil] at hr
      simp [ROSim, rightMove, hr, hd, roCur, roAdv]
  | cons b r =>
      simp only [List.tail_cons] at hr
      cases r with
      | nil =>
          simp [ROSim, rightMove, hr, hd, roCur, roAdv]
      | cons b2 r2 =>
          simp [ROSim, rightMove, hr, hd, roCur, roAdv]

-- ── 微元件 C1：讀取 W 當前符號 `readWCurProg`（佔 `[b, b + 7)`）──────────────

def readWCurProg (b : Nat) (nextOf : Sym → Nat) : Program :=
  [ mT b (b + 1) none Move.R none,
    mT (b + 1) (b + 2) (some (some false)) Move.R none,
    mT (b + 1) (b + 3) (some (some true)) Move.R none,
    mT (b + 2) (b + 4) (some (some false)) Move.L none,
    mT (b + 2) (b + 5) (some (some true)) Move.L none,
    mT (b + 3) (b + 6) none Move.L none,
    mT (b + 4) (nextOf none) none Move.L none,
    mT (b + 5) (nextOf (some false)) none Move.L none,
    mT (b + 6) (nextOf (some true)) none Move.L none ]

theorem readWCurProg_q_range (b : Nat) (nextOf : Sym → Nat) :
    ∀ t ∈ readWCurProg b nextOf, b ≤ t.q ∧ t.q < b + 7 := by
  intro t ht
  simp only [readWCurProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [mT_q]; try omega)

theorem readWCurProg_run (b : Nat) (nextOf : Sym → Nat) (xt yt : Tape)
    (wl wr : List Sym) (wc : Sym) :
    RunsIn (readWCurProg b nextOf) b (b + 7) 4
      (wcfg b xt yt wl none (encSym wc ++ wr))
      (wcfg (nextOf wc) xt yt wl none (encSym wc ++ wr)) := by
  have h1 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
    (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [hd, mT, wcfg, enabled, optMatch])])
    (applyT_R (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) wl (encSym wc ++ wr))
  cases wc with
  | none =>
      have h2 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
        (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [encSym, hd, mT, wcfg, enabled, optMatch])])
        (applyT_R (q := b + 1) (q' := b + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
          (none :: wl) (some false :: wr))
      have h3 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
        (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b + 2) (q' := b + 4) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
          (some false :: none :: wl) wr)
      have h4 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
        (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b + 4) (q' := nextOf none) (d := none) (c0 := some false) (xt := xt) (yt := yt)
          (none :: wl) (some false :: wr))
      simpa [encSym, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 h4))
  | some bw =>
      cases bw with
      | false =>
          have h2 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
            (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [encSym, hd, mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 1) (q' := b + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
              (none :: wl) (some true :: wr))
          have h3 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
            (by unfold readWCurProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 2) (q' := b + 5) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
              (some false :: none :: wl) wr)
          have h4 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
            (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 5) (q' := nextOf (some false)) (d := none) (c0 := some false) (xt := xt) (yt := yt)
              (none :: wl) (some true :: wr))
          simpa [encSym, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 h4))
      | true =>
          have h2 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
            (by unfold readWCurProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (by simp [encSym, hd, mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 1) (q' := b + 3) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
              (none :: wl) (some false :: wr))
          have h3 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
            (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 3) (q' := b + 6) (d := none) (c0 := some false) (xt := xt) (yt := yt)
              (some true :: none :: wl) wr)
          have h4 := RunsIn.singleW (sub := readWCurProg b nextOf) (lo := b) (hi := b + 7) (by omega) (by omega)
            (by unfold readWCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_L (q := b + 6) (q' := nextOf (some true)) (d := none) (c0 := some true) (xt := xt) (yt := yt)
              (none :: wl) (some false :: wr))
          simpa [encSym, hd] using RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 h4))

-- ── 微元件 C2：讀取 Y 當前符號 `readYCurProg`（佔 `[b, b + 11)`）──────────────

def readYCurProg (b : Nat) (nextOf : Sym → Nat) : Program :=
  [ mT b (b + 1) none Move.L none,
    mT (b + 1) (b + 1) (some (some false)) Move.L none,
    mT (b + 1) (b + 1) (some (some true)) Move.L none,
    mT (b + 1) (b + 2) (some none) Move.L none,
    mT (b + 2) (b + 2) (some (some false)) Move.L none,
    mT (b + 2) (b + 2) (some (some true)) Move.L none,
    mT (b + 2) (b + 3) (some none) Move.R none,
    mT (b + 3) (b + 3) (some (some false)) Move.R none,
    mT (b + 3) (b + 10) (some none) Move.R none,
    mT (b + 3) (b + 4) (some (some true)) Move.R none,
    mT (b + 4) (b + 5) (some (some false)) Move.R none,
    mT (b + 4) (b + 7) (some (some true)) Move.R none,
    mT (b + 5) (b + 5) (some (some false)) Move.R none,
    mT (b + 5) (b + 5) (some (some true)) Move.R none,
    mT (b + 5) (b + 8) (some none) Move.R none,
    mT (b + 7) (b + 7) (some (some false)) Move.R none,
    mT (b + 7) (b + 7) (some (some true)) Move.R none,
    mT (b + 7) (b + 9) (some none) Move.R none,
    mT (b + 8) (b + 8) (some (some false)) Move.R none,
    mT (b + 8) (b + 8) (some (some true)) Move.R none,
    mT (b + 8) (nextOf (some false)) (some none) Move.N none,
    mT (b + 9) (b + 9) (some (some false)) Move.R none,
    mT (b + 9) (b + 9) (some (some true)) Move.R none,
    mT (b + 9) (nextOf (some true)) (some none) Move.N none,
    mT (b + 10) (b + 10) (some (some false)) Move.R none,
    mT (b + 10) (b + 10) (some (some true)) Move.R none,
    mT (b + 10) (nextOf none) (some none) Move.N none ]

theorem readYCurProg_q_range (b : Nat) (nextOf : Sym → Nat) :
    ∀ t ∈ readYCurProg b nextOf, b ≤ t.q ∧ t.q < b + 11 := by
  intro t ht
  simp only [readYCurProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

private theorem scanL_at_rule {sub : Program} {lo hi s s_exit : Nat}
    (hlo : lo ≤ s) (hhi : s < hi)
    (hF : ∀ x y l r, firstMatch sub (wcfg s x y l (some false) r) =
        some (mT s s (some (some false)) Move.L none))
    (hT : ∀ x y l r, firstMatch sub (wcfg s x y l (some true) r) =
        some (mT s s (some (some true)) Move.L none))
    (hN : ∀ x y l r, firstMatch sub (wcfg s x y l none r) =
        some (mT s s_exit (some none) Move.L none))
    (A : List Sym) (hA : nbL A) (xt yt : Tape) (L wr : List Sym) :
    RunsIn sub lo hi (A.length + 1)
      (wcfg s xt yt (A ++ none :: L).tail (hd (A ++ none :: L)) wr)
      (wcfg s_exit xt yt L.tail (hd L) (none :: A.reverse ++ wr)) := by
  have h1 := sub_scanL_eq hlo hhi hT hF A hA xt yt (A ++ none :: L).tail wr
    (hd (A ++ none :: L)) none L (hd_cons_tail_append A none L)
  have h2 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) hlo hhi (hN xt yt L (A.reverse ++ wr))
    (applyT_L (q := s) (q' := s_exit) (d := some none) (c0 := none) (xt := xt) (yt := yt) L (A.reverse ++ wr))
  exact RunsIn.trans h1 h2

private theorem scanL_toR_rule {sub : Program} {lo hi s s_exit : Nat}
    (hlo : lo ≤ s) (hhi : s < hi)
    (hF : ∀ x y l r, firstMatch sub (wcfg s x y l (some false) r) =
        some (mT s s (some (some false)) Move.L none))
    (hT : ∀ x y l r, firstMatch sub (wcfg s x y l (some true) r) =
        some (mT s s (some (some true)) Move.L none))
    (hN : ∀ x y l r, firstMatch sub (wcfg s x y l none r) =
        some (mT s s_exit (some none) Move.R none))
    (A : List Sym) (hA : nbL A) (xt yt : Tape) (L wr : List Sym) :
    RunsIn sub lo hi (A.length + 1)
      (wcfg s xt yt (A ++ none :: L).tail (hd (A ++ none :: L)) wr)
      (wcfg s_exit xt yt (none :: L) (hd (A.reverse ++ wr)) (A.reverse ++ wr).tail) := by
  have h1 := sub_scanL_eq hlo hhi hT hF A hA xt yt (A ++ none :: L).tail wr
    (hd (A ++ none :: L)) none L (hd_cons_tail_append A none L)
  have h2 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) hlo hhi (hN xt yt L (A.reverse ++ wr))
    (applyT_R (q := s) (q' := s_exit) (d := some none) (c0 := none) (xt := xt) (yt := yt) L (A.reverse ++ wr))
  exact RunsIn.trans h1 h2

private theorem scanR_toR_rule {sub : Program} {lo hi s s_exit : Nat}
    (hlo : lo ≤ s) (hhi : s < hi)
    (hF : ∀ x y l r, firstMatch sub (wcfg s x y l (some false) r) =
        some (mT s s (some (some false)) Move.R none))
    (hT : ∀ x y l r, firstMatch sub (wcfg s x y l (some true) r) =
        some (mT s s (some (some true)) Move.R none))
    (hN : ∀ x y l r, firstMatch sub (wcfg s x y l none r) =
        some (mT s s_exit (some none) Move.R none))
    (A : List Sym) (hA : nbL A) (xt yt : Tape) (wl R : List Sym) :
    RunsIn sub lo hi (A.length + 1)
      (wcfg s xt yt wl (hd (A ++ none :: R)) (A ++ none :: R).tail)
      (wcfg s_exit xt yt (none :: A.reverse ++ wl) (hd R) R.tail) := by
  have h1 := sub_scanR_eq hlo hhi hT hF A hA xt yt wl (A ++ none :: R).tail
    (hd (A ++ none :: R)) none R (hd_cons_tail_append A none R)
  have h2 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) hlo hhi (hN xt yt (A.reverse ++ wl) R)
    (applyT_R (q := s) (q' := s_exit) (d := some none) (c0 := none) (xt := xt) (yt := yt) (A.reverse ++ wl) R)
  exact RunsIn.trans h1 h2

private theorem scanR_toN_rule {sub : Program} {lo hi s s_exit : Nat}
    (hlo : lo ≤ s) (hhi : s < hi)
    (hF : ∀ x y l r, firstMatch sub (wcfg s x y l (some false) r) =
        some (mT s s (some (some false)) Move.R none))
    (hT : ∀ x y l r, firstMatch sub (wcfg s x y l (some true) r) =
        some (mT s s (some (some true)) Move.R none))
    (hN : ∀ x y l r, firstMatch sub (wcfg s x y l none r) =
        some (mT s s_exit (some none) Move.N none))
    (A : List Sym) (hA : nbL A) (xt yt : Tape) (wl R : List Sym) :
    RunsIn sub lo hi (A.length + 1)
      (wcfg s xt yt wl (hd (A ++ none :: R)) (A ++ none :: R).tail)
      (wcfg s_exit xt yt (A.reverse ++ wl) none R) := by
  have h1 := sub_scanR_eq hlo hhi hT hF A hA xt yt wl (A ++ none :: R).tail
    (hd (A ++ none :: R)) none R (hd_cons_tail_append A none R)
  have h2 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) hlo hhi (hN xt yt (A.reverse ++ wl) R)
    (applyT_N (q := s) (q' := s_exit) (d := some none) (c0 := none) (xt := xt) (yt := yt) (A.reverse ++ wl) R)
  exact RunsIn.trans h1 h2

theorem readYCurProg_run (b : Nat) (nextOf : Sym → Nat) (xt yt : Tape)
    (W_L R_tot : List Sym) (hWL : nbL W_L) (yDone : Nat) (yRem : List Bool) (G_rest : List Sym) :
    ∃ steps : Nat,
      steps ≤ 2 * W_L.length + 2 * (encRO yDone yRem).length + 8 ∧
      RunsIn (readYCurProg b nextOf) b (b + 11) steps
        (wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
        (wcfg (nextOf (roCur yRem)) xt yt
          (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot) := by
  let sub := readYCurProg b nextOf
  let Y := encRO yDone yRem
  let L_y := Y.reverse ++ none :: G_rest
  have hYnb : nbL Y := nbL_encRO yDone yRem
  have hYrnb : nbL Y.reverse := nbL_reverse hYnb
  have h0 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
    (by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
      (W_L ++ none :: L_y) R_tot)
  have h1 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 1) (s_exit := b + 2)
    (by omega) (by omega)
    (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    W_L hWL xt yt L_y (none :: R_tot)
  have h2 := scanL_toR_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 2) (s_exit := b + 3)
    (by omega) (by omega)
    (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    Y.reverse hYrnb xt yt G_rest (none :: W_L.reverse ++ none :: R_tot)
  have hpre := RunsIn.trans h0 (RunsIn.trans h1 h2)
  simp only [List.reverse_reverse, List.append_assoc] at hpre
  let restW := W_L.reverse ++ none :: R_tot
  cases hy : yRem with
  | nil =>
      have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 11) (s := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (2 * yDone) xt yt (none :: G_rest)
        (repS (2 * yDone) (some false) ++ none :: restW).tail
        (hd (repS (2 * yDone) (some false) ++ none :: restW))
        none restW
        (hd_cons_tail_append (repS (2 * yDone) (some false)) none restW)
      have hn := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by
          unfold sub readYCurProg; skip_ne
          rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_R (q := b + 3) (q' := b + 10) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          (repS (2 * yDone) (some false) ++ none :: G_rest) restW)
      have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 10) (s_exit := nextOf none)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        W_L.reverse (nbL_reverse hWL) xt yt (none :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tot
      have hs1 := RunsIn.trans hskip hn
      have hs2 := RunsIn.trans_eq hs1 (by simp [restW, List.append_assoc]) hback
      have hs3 := RunsIn.trans_eq hpre (by simp [Y, encRO, hy, restW, List.append_assoc]) hs2
      have htot := RunsIn.cast
        (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
        (c₂' := wcfg (nextOf (roCur yRem)) xt yt
          (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
        (by simp [L_y, Y, encRO, hy, repS_reverse, List.append_assoc])
        (by simp [roCur, hy, Y, encRO, L_y, repS_reverse, List.append_assoc])
        hs3
      refine ⟨_, ?_, by simpa [hy] using htot⟩
      simp only [Y, encRO, hy, List.flatMap_nil, List.append_nil, List.length_reverse, repS_length]
      omega
  | cons bit r =>
      let remTail := r.flatMap (fun x => [some true, some x])
      let R_tail := remTail ++ none :: restW
      let R_bit := some bit :: R_tail
      let R_after := some true :: R_bit
      have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 11) (s := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (2 * yDone) xt yt (none :: G_rest)
        (repS (2 * yDone) (some false) ++ R_after).tail
        (hd (repS (2 * yDone) (some false) ++ R_after))
        (some true) R_bit
        (hd_cons_tail_append (repS (2 * yDone) (some false)) (some true) R_bit)
      have ht := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by
          unfold sub readYCurProg; skip_ne
          rw [firstMatch_neg _ _ _ (enT_false_no _ _),
            firstMatch_neg _ _ _ (by simp [mT, wcfg, enabled, optMatch]),
            firstMatch_pos _ _ _ (enT_true _ _)])
        (applyT_R (q := b + 3) (q' := b + 4) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
          (repS (2 * yDone) (some false) ++ none :: G_rest) R_bit)
      cases bit with
      | false =>
          have hb := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
            (by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false _ _)])
            (applyT_R (q := b + 4) (q' := b + 5) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
              (some true :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tail)
          have hfin := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 5) (s_exit := b + 8)
            (by omega) (by omega)
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            remTail (nbL_roTail r) xt yt
            (some false :: some true :: repS (2 * yDone) (some false) ++ none :: G_rest) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 8) (s_exit := nextOf (some false))
            (by omega) (by omega)
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt
            (none :: remTail.reverse ++ some false :: some true :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tot
          have hs1 := RunsIn.trans_eq hskip (by rfl) ht
          have hs2 := RunsIn.trans_eq hs1 (by simp [R_bit, hd]) hb
          have hs3 := RunsIn.trans_eq hs2 (by simp [R_tail, hd, List.append_assoc]) hfin
          have hs4 := RunsIn.trans_eq hs3 (by simp [restW, List.append_assoc]) hback
          have hs5 := RunsIn.trans_eq hpre (by simp [Y, encRO, hy, R_after, R_bit, R_tail, restW, remTail, List.flatMap_cons, List.append_assoc]) hs4
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
            (c₂' := wcfg (nextOf (roCur yRem)) xt yt
              (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
            (by simp [L_y, Y, encRO, hy, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            (by simp [roCur, hy, Y, encRO, L_y, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            hs5
          refine ⟨_, ?_, by simpa [hy] using htot⟩
          simp only [Y, encRO, hy, remTail, List.flatMap_cons, List.length_append, List.length_reverse,
            repS_length, List.length_cons]
          omega
      | true =>
          have hb := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
            (by
              unfold sub readYCurProg; skip_ne
              rw [firstMatch_neg _ _ _ (enT_false_no _ _), firstMatch_pos _ _ _ (enT_true _ _)])
            (applyT_R (q := b + 4) (q' := b + 7) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
              (some true :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tail)
          have hfin := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 7) (s_exit := b + 9)
            (by omega) (by omega)
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            remTail (nbL_roTail r) xt yt
            (some true :: some true :: repS (2 * yDone) (some false) ++ none :: G_rest) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 9) (s_exit := nextOf (some true))
            (by omega) (by omega)
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readYCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt
            (none :: remTail.reverse ++ some true :: some true :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tot
          have hs1 := RunsIn.trans_eq hskip (by rfl) ht
          have hs2 := RunsIn.trans_eq hs1 (by simp [R_bit, hd]) hb
          have hs3 := RunsIn.trans_eq hs2 (by simp [R_tail, hd, List.append_assoc]) hfin
          have hs4 := RunsIn.trans_eq hs3 (by simp [restW, List.append_assoc]) hback
          have hs5 := RunsIn.trans_eq hpre (by simp [Y, encRO, hy, R_after, R_bit, R_tail, restW, remTail, List.flatMap_cons, List.append_assoc]) hs4
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
            (c₂' := wcfg (nextOf (roCur yRem)) xt yt
              (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
            (by simp [L_y, Y, encRO, hy, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            (by simp [roCur, hy, Y, encRO, L_y, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            hs5
          refine ⟨_, ?_, by simpa [hy] using htot⟩
          simp only [Y, encRO, hy, remTail, List.flatMap_cons, List.length_append, List.length_reverse,
            repS_length, List.length_cons]
          omega

-- ── 微元件 C3：讀取 X 當前符號 `readXCurProg`（佔 `[b, b + 14)`）──────────────

def readXCurProg (b : Nat) (nextOf : Sym → Nat) : Program :=
  [ mT b (b + 1) none Move.L none,
    mT (b + 1) (b + 1) (some (some false)) Move.L none,
    mT (b + 1) (b + 1) (some (some true)) Move.L none,
    mT (b + 1) (b + 2) (some none) Move.L none,
    mT (b + 2) (b + 2) (some (some false)) Move.L none,
    mT (b + 2) (b + 2) (some (some true)) Move.L none,
    mT (b + 2) (b + 3) (some none) Move.L none,
    mT (b + 3) (b + 3) (some (some false)) Move.L none,
    mT (b + 3) (b + 3) (some (some true)) Move.L none,
    mT (b + 3) (b + 4) (some none) Move.R none,
    mT (b + 4) (b + 4) (some (some false)) Move.R none,
    mT (b + 4) (b + 8) (some none) Move.R none,
    mT (b + 4) (b + 5) (some (some true)) Move.R none,
    mT (b + 5) (b + 6) (some (some false)) Move.R none,
    mT (b + 5) (b + 7) (some (some true)) Move.R none,
    mT (b + 6) (b + 6) (some (some false)) Move.R none,
    mT (b + 6) (b + 6) (some (some true)) Move.R none,
    mT (b + 6) (b + 9) (some none) Move.R none,
    mT (b + 7) (b + 7) (some (some false)) Move.R none,
    mT (b + 7) (b + 7) (some (some true)) Move.R none,
    mT (b + 7) (b + 10) (some none) Move.R none,
    mT (b + 8) (b + 8) (some (some false)) Move.R none,
    mT (b + 8) (b + 8) (some (some true)) Move.R none,
    mT (b + 8) (b + 11) (some none) Move.R none,
    mT (b + 9) (b + 9) (some (some false)) Move.R none,
    mT (b + 9) (b + 9) (some (some true)) Move.R none,
    mT (b + 9) (b + 12) (some none) Move.R none,
    mT (b + 10) (b + 10) (some (some false)) Move.R none,
    mT (b + 10) (b + 10) (some (some true)) Move.R none,
    mT (b + 10) (b + 13) (some none) Move.R none,
    mT (b + 11) (b + 11) (some (some false)) Move.R none,
    mT (b + 11) (b + 11) (some (some true)) Move.R none,
    mT (b + 11) (nextOf none) (some none) Move.N none,
    mT (b + 12) (b + 12) (some (some false)) Move.R none,
    mT (b + 12) (b + 12) (some (some true)) Move.R none,
    mT (b + 12) (nextOf (some false)) (some none) Move.N none,
    mT (b + 13) (b + 13) (some (some false)) Move.R none,
    mT (b + 13) (b + 13) (some (some true)) Move.R none,
    mT (b + 13) (nextOf (some true)) (some none) Move.N none ]

theorem readXCurProg_q_range (b : Nat) (nextOf : Sym → Nat) :
    ∀ t ∈ readXCurProg b nextOf, b ≤ t.q ∧ t.q < b + 14 := by
  intro t ht
  simp only [readXCurProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

theorem readXCurProg_run (b : Nat) (nextOf : Sym → Nat) (xt yt : Tape)
    (W_L R_tot : List Sym) (hWL : nbL W_L) (xDone yDone : Nat) (xRem yRem : List Bool) (G : List Sym) :
    ∃ steps : Nat,
      steps ≤ 2 * W_L.length + 2 * (encRO yDone yRem).length + 2 * (encRO xDone xRem).length + 12 ∧
      RunsIn (readXCurProg b nextOf) b (b + 14) steps
        (wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
        (wcfg (nextOf (roCur xRem)) xt yt
          (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot) := by
  let sub := readXCurProg b nextOf
  let Y := encRO yDone yRem
  let X := encRO xDone xRem
  let L_y := Y.reverse ++ none :: X.reverse ++ none :: G
  let L_x := X.reverse ++ none :: G
  have hYnb : nbL Y := nbL_encRO yDone yRem
  have hXnb : nbL X := nbL_encRO xDone xRem
  let restW := W_L.reverse ++ none :: R_tot
  let restY := Y ++ none :: restW
  have h0 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 14) (by omega) (by omega)
    (by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
      (W_L ++ none :: L_y) R_tot)
  have h1 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 1) (s_exit := b + 2)
    (by omega) (by omega)
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    W_L hWL xt yt L_y (none :: R_tot)
  have h2 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 2) (s_exit := b + 3)
    (by omega) (by omega)
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    Y.reverse (nbL_reverse hYnb) xt yt L_x (none :: restW)
  have h3 := scanL_toR_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 3) (s_exit := b + 4)
    (by omega) (by omega)
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
    X.reverse (nbL_reverse hXnb) xt yt G (none :: restY)
  have hp01 := RunsIn.trans h0 h1
  have hp012 := RunsIn.trans_eq hp01 (by simp [L_y, L_x, restW, List.append_assoc]) h2
  have hpre := RunsIn.trans_eq hp012 (by simp [L_x, restY, restW, List.append_assoc]) h3
  simp only [List.reverse_reverse, List.append_assoc] at hpre
  cases hx : xRem with
  | nil =>
      have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 14) (s := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (2 * xDone) xt yt (none :: G)
        (repS (2 * xDone) (some false) ++ none :: restY).tail
        (hd (repS (2 * xDone) (some false) ++ none :: restY))
        none restY
        (hd_cons_tail_append (repS (2 * xDone) (some false)) none restY)
      have hn := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 14) (by omega) (by omega)
        (by
          unfold sub readXCurProg; skip_ne
          rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_R (q := b + 4) (q' := b + 8) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          (repS (2 * xDone) (some false) ++ none :: G) restY)
      have hyback := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 8) (s_exit := b + 11)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        Y hYnb xt yt (none :: repS (2 * xDone) (some false) ++ none :: G) restW
      have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 11) (s_exit := nextOf none)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        W_L.reverse (nbL_reverse hWL) xt yt (none :: Y.reverse ++ none :: repS (2 * xDone) (some false) ++ none :: G) R_tot
      have hs1 := RunsIn.trans hskip hn
      have hs2 := RunsIn.trans_eq hs1 (by simp [restY, List.append_assoc]) hyback
      have hs3 := RunsIn.trans_eq hs2 (by simp [restW, List.append_assoc]) hback
      have hs4 := RunsIn.trans_eq hpre (by simp [X, encRO, hx, restY, restW, List.append_assoc]) hs3
      have htot := RunsIn.cast
        (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
        (c₂' := wcfg (nextOf (roCur xRem)) xt yt
          (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
        (by simp [L_y, L_x, Y, X, encRO, hx, repS_reverse, List.append_assoc])
        (by simp [roCur, hx, Y, X, encRO, L_y, L_x, repS_reverse, List.append_assoc])
        hs4
      refine ⟨_, ?_, by simpa [hx] using htot⟩
      simp only [Y, X, encRO, hx, List.flatMap_nil, List.append_nil, List.length_reverse, repS_length]
      omega
  | cons bit r =>
      let remTail := r.flatMap (fun x => [some true, some x])
      let R_tail := remTail ++ none :: restY
      let R_bit := some bit :: R_tail
      let R_after := some true :: R_bit
      have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 14) (s := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (2 * xDone) xt yt (none :: G)
        (repS (2 * xDone) (some false) ++ R_after).tail
        (hd (repS (2 * xDone) (some false) ++ R_after))
        (some true) R_bit
        (hd_cons_tail_append (repS (2 * xDone) (some false)) (some true) R_bit)
      have ht := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 14) (by omega) (by omega)
        (by
          unfold sub readXCurProg; skip_ne
          rw [firstMatch_neg _ _ _ (enT_false_no _ _),
            firstMatch_neg _ _ _ (by simp [mT, wcfg, enabled, optMatch]),
            firstMatch_pos _ _ _ (enT_true _ _)])
        (applyT_R (q := b + 4) (q' := b + 5) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
          (repS (2 * xDone) (some false) ++ none :: G) R_bit)
      cases bit with
      | false =>
          have hb := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 14) (by omega) (by omega)
            (by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false _ _)])
            (applyT_R (q := b + 5) (q' := b + 6) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
              (some true :: repS (2 * xDone) (some false) ++ none :: G) R_tail)
          have hxfin := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 6) (s_exit := b + 9)
            (by omega) (by omega)
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            remTail (nbL_roTail r) xt yt
            (some false :: some true :: repS (2 * xDone) (some false) ++ none :: G) restY
          have hyback := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 9) (s_exit := b + 12)
            (by omega) (by omega)
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            Y hYnb xt yt
            (none :: remTail.reverse ++ some false :: some true :: repS (2 * xDone) (some false) ++ none :: G) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 12) (s_exit := nextOf (some false))
            (by omega) (by omega)
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt
            (none :: Y.reverse ++ none :: remTail.reverse ++ some false :: some true :: repS (2 * xDone) (some false) ++ none :: G) R_tot
          have hs1 := RunsIn.trans_eq hskip (by rfl) ht
          have hs2 := RunsIn.trans_eq hs1 (by simp [R_bit, hd]) hb
          have hs3 := RunsIn.trans_eq hs2 (by simp [R_tail, hd, List.append_assoc]) hxfin
          have hs4 := RunsIn.trans_eq hs3 (by simp [restY, List.append_assoc]) hyback
          have hs5 := RunsIn.trans_eq hs4 (by simp [restW, List.append_assoc]) hback
          have hs6 := RunsIn.trans_eq hpre (by simp [X, encRO, hx, R_after, R_bit, R_tail, restY, restW, remTail, List.flatMap_cons, List.append_assoc]) hs5
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
            (c₂' := wcfg (nextOf (roCur xRem)) xt yt
              (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
            (by simp [L_y, L_x, Y, X, encRO, hx, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            (by simp [roCur, hx, Y, X, encRO, L_y, L_x, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            hs6
          refine ⟨_, ?_, by simpa [hx] using htot⟩
          simp only [Y, X, encRO, hx, remTail, List.flatMap_cons, List.length_append, List.length_reverse,
            repS_length, List.length_cons]
          omega
      | true =>
          have hb := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 14) (by omega) (by omega)
            (by
              unfold sub readXCurProg; skip_ne
              rw [firstMatch_neg _ _ _ (enT_false_no _ _), firstMatch_pos _ _ _ (enT_true _ _)])
            (applyT_R (q := b + 5) (q' := b + 7) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
              (some true :: repS (2 * xDone) (some false) ++ none :: G) R_tail)
          have hxfin := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 7) (s_exit := b + 10)
            (by omega) (by omega)
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            remTail (nbL_roTail r) xt yt
            (some true :: some true :: repS (2 * xDone) (some false) ++ none :: G) restY
          have hyback := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 10) (s_exit := b + 13)
            (by omega) (by omega)
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            Y hYnb xt yt
            (none :: remTail.reverse ++ some true :: some true :: repS (2 * xDone) (some false) ++ none :: G) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 14) (s := b + 13) (s_exit := nextOf (some true))
            (by omega) (by omega)
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub readXCurProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt
            (none :: Y.reverse ++ none :: remTail.reverse ++ some true :: some true :: repS (2 * xDone) (some false) ++ none :: G) R_tot
          have hs1 := RunsIn.trans_eq hskip (by rfl) ht
          have hs2 := RunsIn.trans_eq hs1 (by simp [R_bit, hd]) hb
          have hs3 := RunsIn.trans_eq hs2 (by simp [R_tail, hd, List.append_assoc]) hxfin
          have hs4 := RunsIn.trans_eq hs3 (by simp [restY, List.append_assoc]) hyback
          have hs5 := RunsIn.trans_eq hs4 (by simp [restW, List.append_assoc]) hback
          have hs6 := RunsIn.trans_eq hpre (by simp [X, encRO, hx, R_after, R_bit, R_tail, restY, restW, remTail, List.flatMap_cons, List.append_assoc]) hs5
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
            (c₂' := wcfg (nextOf (roCur xRem)) xt yt
              (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
            (by simp [L_y, L_x, Y, X, encRO, hx, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            (by simp [roCur, hx, Y, X, encRO, L_y, L_x, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            hs6
          refine ⟨_, ?_, by simpa [hx] using htot⟩
          simp only [Y, X, encRO, hx, remTail, List.flatMap_cons, List.length_append, List.length_reverse,
            repS_length, List.length_cons]
          omega

-- ── 微元件 D1 & D2：推進 Y/X 只讀頭 `advYProg` `[b, b + 8)` / `advXProg` `[b, b + 9)` ─

private theorem encRO_succ_rev (d : Nat) (r : List Bool) :
    (r.flatMap (fun x => [some true, some x])).reverse ++
      some false :: some false :: repS (2 * d) (some false) =
    (encRO (d + 1) r).reverse := by
  simp only [encRO, show 2 * (d + 1) = 2 * d + 2 by omega, repS_add]
  simp [repS, repS_reverse, List.append_assoc]

private theorem encRO_succ_rev_append (d : Nat) (r : List Bool) (tail : List Sym) :
    (r.flatMap (fun x => [some true, some x])).reverse ++
      (some false :: some false :: (repS (2 * d) (some false) ++ tail)) =
    (encRO (d + 1) r).reverse ++ tail := by
  rw [← encRO_succ_rev]
  simp [List.append_assoc]

def advYProg (b next : Nat) : Bool → Program
  | false => [mT b next none Move.N none]
  | true =>
      [ mT b (b + 1) none Move.L none,
        mT (b + 1) (b + 1) (some (some false)) Move.L none,
        mT (b + 1) (b + 1) (some (some true)) Move.L none,
        mT (b + 1) (b + 2) (some none) Move.L none,
        mT (b + 2) (b + 2) (some (some false)) Move.L none,
        mT (b + 2) (b + 2) (some (some true)) Move.L none,
        mT (b + 2) (b + 3) (some none) Move.R none,
        mT (b + 3) (b + 3) (some (some false)) Move.R none,
        mT (b + 3) (b + 7) (some none) Move.R none,
        mT (b + 3) (b + 4) (some (some true)) Move.R (some (some false)),
        mT (b + 4) (b + 5) none Move.R (some (some false)),
        mT (b + 5) (b + 5) (some (some false)) Move.R none,
        mT (b + 5) (b + 5) (some (some true)) Move.R none,
        mT (b + 5) (b + 7) (some none) Move.R none,
        mT (b + 7) (b + 7) (some (some false)) Move.R none,
        mT (b + 7) (b + 7) (some (some true)) Move.R none,
        mT (b + 7) next (some none) Move.N none ]

theorem advYProg_q_range (b next : Nat) (my : Bool) :
    ∀ t ∈ advYProg b next my, b ≤ t.q ∧ t.q < b + 8 := by
  intro t ht
  cases my with
  | false =>
      simp only [advYProg, List.mem_singleton] at ht
      subst ht; simp [mT_q]
  | true =>
      simp only [advYProg, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

theorem advYProg_run (b next : Nat) (my : Bool) (xt yt : Tape)
    (W_L R_tot : List Sym) (hWL : nbL W_L) (yDone : Nat) (yRem : List Bool) (G_rest : List Sym) :
    let nxt := if my then roAdv yDone yRem else (yDone, yRem)
    ∃ steps : Nat,
      steps ≤ 2 * W_L.length + 2 * (encRO yDone yRem).length + 8 ∧
      RunsIn (advYProg b next my) b (b + 8) steps
        (wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
        (wcfg next xt yt
          (W_L ++ none :: (encRO nxt.1 nxt.2).reverse ++ none :: G_rest) none R_tot) := by
  cases my with
  | false =>
      refine ⟨1, by omega, ?_⟩
      exact RunsIn.singleW (by omega) (by omega)
        (by simp [advYProg, firstMatch, enabled, optMatch, mT, wcfg])
        (applyT_N (q := b) (q' := next) (d := none) (c0 := none) (xt := xt) (yt := yt) _ _)
  | true =>
      let sub := advYProg b next true
      let Y := encRO yDone yRem
      let L_y := Y.reverse ++ none :: G_rest
      have hYnb : nbL Y := nbL_encRO yDone yRem
      let restW := W_L.reverse ++ none :: R_tot
      have h0 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 8) (by omega) (by omega)
        (by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          (W_L ++ none :: L_y) R_tot)
      have h1 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 8) (s := b + 1) (s_exit := b + 2)
        (by omega) (by omega)
        (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        W_L hWL xt yt L_y (none :: R_tot)
      have h2 := scanL_toR_rule (sub := sub) (lo := b) (hi := b + 8) (s := b + 2) (s_exit := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        Y.reverse (nbL_reverse hYnb) xt yt G_rest (none :: restW)
      have hpre := RunsIn.trans h0 (RunsIn.trans h1 h2)
      simp only [List.reverse_reverse, List.append_assoc] at hpre
      cases hy : yRem with
      | nil =>
          have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 8) (s := b + 3)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (2 * yDone) xt yt (none :: G_rest)
            (repS (2 * yDone) (some false) ++ none :: restW).tail
            (hd (repS (2 * yDone) (some false) ++ none :: restW))
            none restW
            (hd_cons_tail_append (repS (2 * yDone) (some false)) none restW)
          have hn := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 8) (by omega) (by omega)
            (by
              unfold sub advYProg; skip_ne
              rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 3) (q' := b + 7) (d := some none) (c0 := none) (xt := xt) (yt := yt)
              (repS (2 * yDone) (some false) ++ none :: G_rest) restW)
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 8) (s := b + 7) (s_exit := next)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt (none :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tot
          have hs1 := RunsIn.trans hskip hn
          have hs2 := RunsIn.trans_eq hs1 (by simp [restW, List.append_assoc]) hback
          have hs3 := RunsIn.trans_eq hpre (by simp [Y, encRO, hy, restW, List.append_assoc]) hs2
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
            (c₂' := wcfg next xt yt
              (W_L ++ none :: (encRO (roAdv yDone yRem).1 (roAdv yDone yRem).2).reverse ++ none :: G_rest) none R_tot)
            (by simp [L_y, Y, encRO, hy, repS_reverse, List.append_assoc])
            (by simp [roAdv, hy, Y, encRO, L_y, repS_reverse, List.append_assoc])
            hs3
          refine ⟨_, ?_, by simpa [hy] using htot⟩
          simp only [Y, encRO, hy, List.flatMap_nil, List.append_nil, List.length_reverse, repS_length]
          omega
      | cons bit r =>
          let remTail := r.flatMap (fun x => [some true, some x])
          let R_tail := remTail ++ none :: restW
          let R_bit := some bit :: R_tail
          let R_after := some true :: R_bit
          have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 8) (s := b + 3)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (2 * yDone) xt yt (none :: G_rest)
            (repS (2 * yDone) (some false) ++ R_after).tail
            (hd (repS (2 * yDone) (some false) ++ R_after))
            (some true) R_bit
            (hd_cons_tail_append (repS (2 * yDone) (some false)) (some true) R_bit)
          have h1w := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 8) (by omega) (by omega)
            (by
              unfold sub advYProg; skip_ne
              rw [firstMatch_neg _ _ _ (enT_false_no _ _),
                firstMatch_neg _ _ _ (by simp [mT, wcfg, enabled, optMatch]),
                firstMatch_pos _ _ _ (enT_true _ _)])
            (applyT_wR (q := b + 3) (q' := b + 4) (d := some (some true)) (b := some false) (c0 := some true)
              (xt := xt) (yt := yt) (repS (2 * yDone) (some false) ++ none :: G_rest) R_bit)
          have h2w := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 8) (by omega) (by omega)
            (by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 4) (q' := b + 5) (d := none) (b := some false) (c0 := some bit)
              (xt := xt) (yt := yt) (some false :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tail)
          have hfin := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 8) (s := b + 5) (s_exit := b + 7)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            remTail (nbL_roTail r) xt yt
            (some false :: some false :: repS (2 * yDone) (some false) ++ none :: G_rest) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 8) (s := b + 7) (s_exit := next)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advYProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt
            (none :: remTail.reverse ++ some false :: some false :: repS (2 * yDone) (some false) ++ none :: G_rest) R_tot
          have hs1 := RunsIn.trans_eq hskip (by rfl) h1w
          have hs2 := RunsIn.trans_eq hs1 (by simp [R_bit, hd]) h2w
          have hs3 := RunsIn.trans_eq hs2 (by simp [R_tail, hd, List.append_assoc]) hfin
          have hs4 := RunsIn.trans_eq hs3 (by simp [restW, List.append_assoc]) hback
          have hs5 := RunsIn.trans_eq hpre (by simp [Y, encRO, hy, R_after, R_bit, R_tail, restW, remTail, List.flatMap_cons, List.append_assoc]) hs4
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: G_rest) none R_tot)
            (c₂' := wcfg next xt yt
              (W_L ++ none :: (encRO (roAdv yDone yRem).1 (roAdv yDone yRem).2).reverse ++ none :: G_rest) none R_tot)
            (by simp [L_y, Y, encRO, hy, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            (by simp [roAdv, hy, remTail, List.reverse_reverse, List.append_assoc, encRO_succ_rev_append])
            hs5
          refine ⟨_, ?_, by simpa [hy] using htot⟩
          simp only [Y, encRO, hy, remTail, List.flatMap_cons, List.length_append, List.length_reverse,
            repS_length, List.length_cons]
          omega

def advXProg (b next : Nat) : Bool → Program
  | false => [mT b next none Move.N none]
  | true =>
      [ mT b (b + 1) none Move.L none,
        mT (b + 1) (b + 1) (some (some false)) Move.L none,
        mT (b + 1) (b + 1) (some (some true)) Move.L none,
        mT (b + 1) (b + 2) (some none) Move.L none,
        mT (b + 2) (b + 2) (some (some false)) Move.L none,
        mT (b + 2) (b + 2) (some (some true)) Move.L none,
        mT (b + 2) (b + 3) (some none) Move.L none,
        mT (b + 3) (b + 3) (some (some false)) Move.L none,
        mT (b + 3) (b + 3) (some (some true)) Move.L none,
        mT (b + 3) (b + 4) (some none) Move.R none,
        mT (b + 4) (b + 4) (some (some false)) Move.R none,
        mT (b + 4) (b + 7) (some none) Move.R none,
        mT (b + 4) (b + 5) (some (some true)) Move.R (some (some false)),
        mT (b + 5) (b + 6) none Move.R (some (some false)),
        mT (b + 6) (b + 6) (some (some false)) Move.R none,
        mT (b + 6) (b + 6) (some (some true)) Move.R none,
        mT (b + 6) (b + 7) (some none) Move.R none,
        mT (b + 7) (b + 7) (some (some false)) Move.R none,
        mT (b + 7) (b + 7) (some (some true)) Move.R none,
        mT (b + 7) (b + 8) (some none) Move.R none,
        mT (b + 8) (b + 8) (some (some false)) Move.R none,
        mT (b + 8) (b + 8) (some (some true)) Move.R none,
        mT (b + 8) next (some none) Move.N none ]

theorem advXProg_q_range (b next : Nat) (mx : Bool) :
    ∀ t ∈ advXProg b next mx, b ≤ t.q ∧ t.q < b + 9 := by
  intro t ht
  cases mx with
  | false =>
      simp only [advXProg, List.mem_singleton] at ht
      subst ht; simp [mT_q]
  | true =>
      simp only [advXProg, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [mT_q]; try omega)

theorem advXProg_run (b next : Nat) (mx : Bool) (xt yt : Tape)
    (W_L R_tot : List Sym) (hWL : nbL W_L) (xDone yDone : Nat) (xRem yRem : List Bool) (G : List Sym) :
    let nxt := if mx then roAdv xDone xRem else (xDone, xRem)
    ∃ steps : Nat,
      steps ≤ 2 * W_L.length + 2 * (encRO yDone yRem).length + 2 * (encRO xDone xRem).length + 10 ∧
      RunsIn (advXProg b next mx) b (b + 9) steps
        (wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
        (wcfg next xt yt
          (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO nxt.1 nxt.2).reverse ++ none :: G) none R_tot) := by
  cases mx with
  | false =>
      refine ⟨1, by omega, ?_⟩
      exact RunsIn.singleW (by omega) (by omega)
        (by simp [advXProg, firstMatch, enabled, optMatch, mT, wcfg])
        (applyT_N (q := b) (q' := next) (d := none) (c0 := none) (xt := xt) (yt := yt) _ _)
  | true =>
      let sub := advXProg b next true
      let Y := encRO yDone yRem
      let X := encRO xDone xRem
      let L_y := Y.reverse ++ none :: X.reverse ++ none :: G
      let L_x := X.reverse ++ none :: G
      have hYnb : nbL Y := nbL_encRO yDone yRem
      have hXnb : nbL X := nbL_encRO xDone xRem
      let restW := W_L.reverse ++ none :: R_tot
      let restY := Y ++ none :: restW
      have h0 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          (W_L ++ none :: L_y) R_tot)
      have h1 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 1) (s_exit := b + 2)
        (by omega) (by omega)
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        W_L hWL xt yt L_y (none :: R_tot)
      have h2 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 2) (s_exit := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        Y.reverse (nbL_reverse hYnb) xt yt L_x (none :: restW)
      have h3 := scanL_toR_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 3) (s_exit := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
        X.reverse (nbL_reverse hXnb) xt yt G (none :: restY)
      have hp01 := RunsIn.trans h0 h1
      have hp012 := RunsIn.trans_eq hp01 (by simp [L_y, L_x, restW, List.append_assoc]) h2
      have hpre := RunsIn.trans_eq hp012 (by simp [L_x, restY, restW, List.append_assoc]) h3
      simp only [List.reverse_reverse, List.append_assoc] at hpre
      cases hx : xRem with
      | nil =>
          have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 9) (s := b + 4)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (2 * xDone) xt yt (none :: G)
            (repS (2 * xDone) (some false) ++ none :: restY).tail
            (hd (repS (2 * xDone) (some false) ++ none :: restY))
            none restY
            (hd_cons_tail_append (repS (2 * xDone) (some false)) none restY)
          have hn := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
            (by
              unfold sub advXProg; skip_ne
              rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_R (q := b + 4) (q' := b + 7) (d := some none) (c0 := none) (xt := xt) (yt := yt)
              (repS (2 * xDone) (some false) ++ none :: G) restY)
          have hyback := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 7) (s_exit := b + 8)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            Y hYnb xt yt (none :: repS (2 * xDone) (some false) ++ none :: G) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 8) (s_exit := next)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt (none :: Y.reverse ++ none :: repS (2 * xDone) (some false) ++ none :: G) R_tot
          have hs1 := RunsIn.trans hskip hn
          have hs2 := RunsIn.trans_eq hs1 (by simp [restY, List.append_assoc]) hyback
          have hs3 := RunsIn.trans_eq hs2 (by simp [restW, List.append_assoc]) hback
          have hs4 := RunsIn.trans_eq hpre (by simp [X, encRO, hx, restY, restW, List.append_assoc]) hs3
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
            (c₂' := wcfg next xt yt
              (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO (roAdv xDone xRem).1 (roAdv xDone xRem).2).reverse ++ none :: G) none R_tot)
            (by simp [L_y, L_x, Y, X, encRO, hx, repS_reverse, List.append_assoc])
            (by simp [roAdv, hx, Y, X, encRO, L_y, L_x, repS_reverse, List.append_assoc])
            hs4
          refine ⟨_, ?_, by simpa [hx] using htot⟩
          simp only [Y, X, encRO, hx, List.flatMap_nil, List.append_nil, List.length_reverse, repS_length]
          omega
      | cons bit r =>
          let remTail := r.flatMap (fun x => [some true, some x])
          let R_tail := remTail ++ none :: restY
          let R_bit := some bit :: R_tail
          let R_after := some true :: R_bit
          have hskip := sub_scanR_repF_eq (sub := sub) (lo := b) (hi := b + 9) (s := b + 4)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (2 * xDone) xt yt (none :: G)
            (repS (2 * xDone) (some false) ++ R_after).tail
            (hd (repS (2 * xDone) (some false) ++ R_after))
            (some true) R_bit
            (hd_cons_tail_append (repS (2 * xDone) (some false)) (some true) R_bit)
          have h1w := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
            (by
              unfold sub advXProg; skip_ne
              rw [firstMatch_neg _ _ _ (enT_false_no _ _),
                firstMatch_neg _ _ _ (by simp [mT, wcfg, enabled, optMatch]),
                firstMatch_pos _ _ _ (enT_true _ _)])
            (applyT_wR (q := b + 4) (q' := b + 5) (d := some (some true)) (b := some false) (c0 := some true)
              (xt := xt) (yt := yt) (repS (2 * xDone) (some false) ++ none :: G) R_bit)
          have h2w := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
            (by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            (applyT_wR (q := b + 5) (q' := b + 6) (d := none) (b := some false) (c0 := some bit)
              (xt := xt) (yt := yt) (some false :: repS (2 * xDone) (some false) ++ none :: G) R_tail)
          have hxfin := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 6) (s_exit := b + 7)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            remTail (nbL_roTail r) xt yt
            (some false :: some false :: repS (2 * xDone) (some false) ++ none :: G) restY
          have hyback := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 7) (s_exit := b + 8)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            Y hYnb xt yt
            (none :: remTail.reverse ++ some false :: some false :: repS (2 * xDone) (some false) ++ none :: G) restW
          have hback := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 8) (s_exit := next)
            (by omega) (by omega)
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_no l r), firstMatch_pos _ _ _ (enT_true l r)])
            (fun x y l r => by unfold sub advXProg; skip_ne; rw [firstMatch_neg _ _ _ (enT_false_nil l r), firstMatch_neg _ _ _ (enT_true_nil l r), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])])
            W_L.reverse (nbL_reverse hWL) xt yt
            (none :: Y.reverse ++ none :: remTail.reverse ++ some false :: some false :: repS (2 * xDone) (some false) ++ none :: G) R_tot
          have hs1 := RunsIn.trans_eq hskip (by rfl) h1w
          have hs2 := RunsIn.trans_eq hs1 (by simp [R_bit, hd]) h2w
          have hs3 := RunsIn.trans_eq hs2 (by simp [R_tail, hd, List.append_assoc]) hxfin
          have hs4 := RunsIn.trans_eq hs3 (by simp [restY, List.append_assoc]) hyback
          have hs5 := RunsIn.trans_eq hs4 (by simp [restW, List.append_assoc]) hback
          have hs6 := RunsIn.trans_eq hpre (by simp [X, encRO, hx, R_after, R_bit, R_tail, restY, restW, remTail, List.flatMap_cons, List.append_assoc]) hs5
          have htot := RunsIn.cast
            (c₁' := wcfg b xt yt (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G) none R_tot)
            (c₂' := wcfg next xt yt
              (W_L ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO (roAdv xDone xRem).1 (roAdv xDone xRem).2).reverse ++ none :: G) none R_tot)
            (by simp [L_y, L_x, Y, X, encRO, hx, remTail, List.flatMap_cons, repS_reverse, List.reverse_append, List.append_assoc])
            (by simp [roAdv, hx, Y, remTail, List.reverse_reverse, List.append_assoc, encRO_succ_rev_append])
            hs6
          refine ⟨_, ?_, by simpa [hx] using htot⟩
          simp only [Y, X, encRO, hx, remTail, List.flatMap_cons, List.length_append, List.length_reverse,
            repS_length, List.length_cons]
          omega

-- ── 步驟 2B：`simWorkProg` 總裝與任意單機多項式模擬 ───────────────────────

private theorem list_range_split (n i : Nat) (hi : i < n) :
    ∃ suf, List.range n = List.range i ++ [i] ++ suf := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · obtain ⟨suf, hsuf⟩ := ih hlt
        exact ⟨suf ++ [n], by rw [hsuf, List.append_assoc, List.append_assoc]⟩
      · exact ⟨[], by simp⟩

private theorem RunsIn.embed_range {n i : Nat} (hi_idx : i < n) (f : Nat → Program)
    {lo lo' hi hi' m : Nat} {c₁ c₂ : Config}
    (hp : ∀ j < i, ∀ t ∈ f j, t.q < lo)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (h : RunsIn (f i) lo hi m c₁ c₂) :
    RunsIn ((List.range n).flatMap f) lo' hi' m c₁ c₂ := by
  obtain ⟨suf, hsuf⟩ := list_range_split n i hi_idx
  have hsplit : (List.range n).flatMap f = (List.range i).flatMap f ++ f i ++ suf.flatMap f := by
    rw [hsuf]
    simp [List.flatMap_append, List.append_assoc]
  refine RunsIn.embed hsplit ?_ hlo hhi h
  intro t ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  rcases ht with ⟨j, hj, hmem⟩
  exact hp j hj t hmem

private theorem flatMap_range_q_range {n lo hi : Nat} (f : Nat → Program)
    (hf : ∀ i < n, ∀ t ∈ f i, lo ≤ t.q ∧ t.q < hi) :
    ∀ t ∈ (List.range n).flatMap f, lo ≤ t.q ∧ t.q < hi := by
  intro t ht
  simp only [List.mem_flatMap, List.mem_range] at ht
  rcases ht with ⟨i, hi_idx, hmem⟩
  exact hf i hi_idx t hmem

private theorem idxOfSym_lt (s : Sym) : idxOfSym s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private theorem roTotal_adv (d : Nat) (r : List Bool) :
    (roAdv d r).1 + (roAdv d r).2.length ≤ d + r.length + 1 := by
  cases r with
  | nil => simp [roAdv]
  | cons b r' => simp [roAdv]; omega

private theorem writeCell_left_len (s : Sym) (w : Tape) : (writeCell s w).left.length = w.left.length := rfl
private theorem writeCell_right_len (s : Sym) (w : Tape) : (writeCell s w).right.length = w.right.length := rfl

private theorem moveTape_left_len_le (mw : Move) (w : Tape) :
    (moveTape mw w).left.length ≤ w.left.length + 1 := by
  cases mw with
  | N => simp [moveTape]
  | R => simp [moveTape, rightMove]
  | L =>
      cases hl : w.left with
      | nil => simp [moveTape, leftMove, hl]
      | cons a as => simp [moveTape, leftMove, hl]; omega

private theorem moveTape_right_len_le (mw : Move) (w : Tape) :
    (moveTape mw w).right.length ≤ w.right.length + 1 := by
  cases mw with
  | N => simp [moveTape]
  | L => simp [moveTape, leftMove]
  | R =>
      cases hr : w.right with
      | nil => simp [moveTape, rightMove, hr]
      | cons a as => simp [moveTape, rightMove, hr]; omega

private theorem run_step_comm (p : Program) (n : Nat) (c : Config) :
    run p (n + 1) c = run p n (step p c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show step p (run p (n + 1) c) = step p (run p n (step p c))
      rw [ih]

private theorem run_of_firstMatch_none {p : Program} {c : Config} (h : firstMatch p c = none) (t : Nat) :
    run p t c = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, ih, step, h]

private theorem firstMatch_none_of_ge_numStates {p : Program} {c : Config} (h : numStates p ≤ c.q) :
    firstMatch p c = none := by
  apply firstMatch_none_forall_ne
  intro tr hmem
  have hlt := q_lt_numStates hmem
  have hne : tr.q ≠ c.q := by omega
  simp [enabled, beq_iff_eq, hne]

def simSlotW : Nat := 1600

def stateEntry (base q : Nat) : Nat := base + q * simSlotW

def yBranchEntry (base q idxD : Nat) : Nat := stateEntry base q + 7 + idxD * 530

def xBranchEntry (base q idxD idxB : Nat) : Nat := yBranchEntry base q idxD + 11 + idxB * 170

def leafEntry (base q idxD idxB idxA : Nat) : Nat := xBranchEntry base q idxD idxB + 14 + idxA * 50

def simTarget (p : Program) (base accExit rejExit q : Nat) : Nat :=
  if q < numStates p then stateEntry base q else if q == 1 then accExit else rejExit

def simLeafProg (p : Program) (base accExit rejExit q : Nat) (a b d : Sym) (lbase : Nat) : Program :=
  match firstMatchSym p q a b d with
  | none => [mT lbase (if q == 1 then accExit else rejExit) none Move.N none]
  | some tr =>
      writeWProg lbase (lbase + 4) tr.wd ++
      moveWProg (lbase + 4) (lbase + 30) tr.mw ++
      advYProg (lbase + 30) (lbase + 38) tr.my ++
      advXProg (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx

theorem simLeafProg_q_range (p : Program) (base accExit rejExit q : Nat) (a b d : Sym) (lbase : Nat) :
    ∀ t ∈ simLeafProg p base accExit rejExit q a b d lbase, lbase ≤ t.q ∧ t.q < lbase + 50 := by
  unfold simLeafProg
  cases firstMatchSym p q a b d with
  | none =>
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht; simp [mT_q]
  | some tr =>
      intro t ht
      simp only [List.mem_append] at ht
      rcases ht with ((ht | ht) | ht) | ht
      · have := writeWProg_q_range lbase (lbase + 4) tr.wd t ht; omega
      · have := moveWProg_q_range (lbase + 4) (lbase + 30) tr.mw t ht; omega
      · have := advYProg_q_range (lbase + 30) (lbase + 38) tr.my t ht; omega
      · have := advXProg_q_range (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx t ht; omega

def simYBranchProg (p : Program) (base accExit rejExit q idxD : Nat) : Program :=
  let d := symOfIdx idxD
  let yb := yBranchEntry base q idxD
  readYCurProg yb (fun b => xBranchEntry base q idxD (idxOfSym b)) ++
  (List.range 3).flatMap (fun idxB =>
    let b := symOfIdx idxB
    let xb := xBranchEntry base q idxD idxB
    readXCurProg xb (fun a => leafEntry base q idxD idxB (idxOfSym a)) ++
    (List.range 3).flatMap (fun idxA =>
      simLeafProg p base accExit rejExit q (symOfIdx idxA) b d (leafEntry base q idxD idxB idxA)))

theorem simYBranchProg_q_range (p : Program) (base accExit rejExit q idxD : Nat) :
    ∀ t ∈ simYBranchProg p base accExit rejExit q idxD,
      yBranchEntry base q idxD ≤ t.q ∧ t.q < yBranchEntry base q idxD + 530 := by
  intro t ht
  unfold simYBranchProg at ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht
  · have := readYCurProg_q_range (yBranchEntry base q idxD) (fun b => xBranchEntry base q idxD (idxOfSym b)) t ht
    omega
  · simp only [List.mem_flatMap, List.mem_range] at ht
    rcases ht with ⟨idxB, hidxB, htB⟩
    simp only [List.mem_append] at htB
    rcases htB with htB | htB
    · have := readXCurProg_q_range (xBranchEntry base q idxD idxB)
        (fun a => leafEntry base q idxD idxB (idxOfSym a)) t htB
      simp only [xBranchEntry] at this ⊢; omega
    · simp only [List.mem_flatMap, List.mem_range] at htB
      rcases htB with ⟨idxA, hidxA, htA⟩
      have := simLeafProg_q_range p base accExit rejExit q (symOfIdx idxA) (symOfIdx idxB) (symOfIdx idxD)
        (leafEntry base q idxD idxB idxA) t htA
      simp only [leafEntry, xBranchEntry] at this ⊢; omega

def simStateProg (p : Program) (base accExit rejExit q : Nat) : Program :=
  let sb := stateEntry base q
  readWCurProg sb (fun d => yBranchEntry base q (idxOfSym d)) ++
  (List.range 3).flatMap (fun idxD => simYBranchProg p base accExit rejExit q idxD)

theorem simStateProg_q_range (p : Program) (base accExit rejExit q : Nat) :
    ∀ t ∈ simStateProg p base accExit rejExit q,
      stateEntry base q ≤ t.q ∧ t.q < stateEntry base q + simSlotW := by
  intro t ht
  unfold simStateProg at ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht
  · have := readWCurProg_q_range (stateEntry base q) (fun d => yBranchEntry base q (idxOfSym d)) t ht
    simp only [simSlotW]; omega
  · simp only [List.mem_flatMap, List.mem_range] at ht
    rcases ht with ⟨idxD, hidxD, htD⟩
    have := simYBranchProg_q_range p base accExit rejExit q idxD t htD
    simp only [yBranchEntry, simSlotW] at this ⊢; omega

def simWorkProg (p : Program) (base accExit rejExit : Nat) : Program :=
  (List.range (numStates p)).flatMap (simStateProg p base accExit rejExit)

theorem simWorkProg_q_range (p : Program) (base accExit rejExit : Nat) :
    ∀ t ∈ simWorkProg p base accExit rejExit,
      base ≤ t.q ∧ t.q < base + numStates p * simSlotW := by
  unfold simWorkProg
  apply flatMap_range_q_range
  intro q hq t ht
  have := simStateProg_q_range p base accExit rejExit q t ht
  simp only [stateEntry] at this
  have hle : (q + 1) * simSlotW ≤ numStates p * simSlotW :=
    Nat.mul_le_mul_right simSlotW hq
  have hq0 : 0 ≤ q * simSlotW := Nat.zero_le _
  have hstep : q * simSlotW + simSlotW = (q + 1) * simSlotW := by rw [Nat.succ_mul]
  omega

private theorem simLeafProg_halt_run (p : Program) (base accExit rejExit q : Nat)
    (a b d : Sym) (lbase : Nat) (hfm : firstMatchSym p q a b d = none)
    (xt yt : Tape) (wl wr : List Sym) :
    RunsIn (simLeafProg p base accExit rejExit q a b d lbase) lbase (lbase + 50) 1
      (wcfg lbase xt yt wl none wr)
      (wcfg (if q == 1 then accExit else rejExit) xt yt wl none wr) := by
  have hsingle := RunsIn.singleW (sub := simLeafProg p base accExit rejExit q a b d lbase)
    (lo := lbase) (hi := lbase + 50) (by omega) (by omega)
    (by simp [simLeafProg, hfm, firstMatch, enabled, optMatch, mT, wcfg])
    (applyT_N (q := lbase) (q' := if q == 1 then accExit else rejExit) (d := none) (c0 := none) (xt := xt) (yt := yt) wl wr)
  exact hsingle

private theorem simLeafProg_step_run (p : Program) (base accExit rejExit : Nat)
    (c : Config) (tr : Trans) (hfm : firstMatchSym p c.q c.x.cur c.y.cur c.w.cur = some tr)
    (lbase : Nat) (xt yt : Tape) (G : List Sym)
    (xDone yDone : Nat) (xRem yRem : List Bool)
    (_hx : ROSim c.x xDone xRem) (_hy : ROSim c.y yDone yRem)
    (wrTail : List Sym) (hwrTail : blL wrTail) :
    let c' := applyTrans tr c
    let xNxt := if tr.mx then roAdv xDone xRem else (xDone, xRem)
    let yNxt := if tr.my then roAdv yDone yRem else (yDone, yRem)
    ∃ steps wr',
      blL wr' ∧
      steps ≤ 8 * c.w.left.length + 4 * c.w.right.length +
        4 * (xDone + xRem.length) + 8 * (yDone + yRem.length) + 56 ∧
      RunsIn (simLeafProg p base accExit rejExit c.q c.x.cur c.y.cur c.w.cur lbase) lbase (lbase + 50) steps
        (wcfg lbase xt yt (simTapeWL G xDone yDone xRem yRem c.w) none (encWR c.w.cur c.w.right ++ wrTail))
        (wcfg (simTarget p base accExit rejExit c'.q) xt yt (simTapeWL G xNxt.1 yNxt.1 xNxt.2 yNxt.2 c'.w) none
          (encWR c'.w.cur c'.w.right ++ wr')) := by
  dsimp only
  let sub := simLeafProg p base accExit rejExit c.q c.x.cur c.y.cur c.w.cur lbase
  have hsub_eq : sub =
      writeWProg lbase (lbase + 4) tr.wd ++
      moveWProg (lbase + 4) (lbase + 30) tr.mw ++
      advYProg (lbase + 30) (lbase + 38) tr.my ++
      advXProg (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx := by
    simp [sub, simLeafProg, hfm]
  let ws1 : Tape := match tr.wd with | none => c.w | some s => writeCell s c.w
  have hws1_cur : ws1.cur = (match tr.wd with | none => c.w.cur | some s => s) := by
    cases hwd : tr.wd <;> simp [ws1, writeCell, hwd]
  have hws1_left : ws1.left = c.w.left := by
    cases hwd : tr.wd <;> simp [ws1, writeCell, hwd]
  have hws1_right : ws1.right = c.w.right := by
    cases hwd : tr.wd <;> simp [ws1, writeCell, hwd]
  -- 1. writeWProg
  obtain ⟨stW, hstW_le, hW_raw⟩ := writeWProg_run lbase (lbase + 4) tr.wd xt yt
    (simTapeWL G xDone yDone xRem yRem c.w) (c.w.right.flatMap encSym ++ wrTail) c.w.cur
  have hW_emb : RunsIn sub lbase (lbase + 50) stW
      (wcfg lbase xt yt (simTapeWL G xDone yDone xRem yRem c.w) none (encWR c.w.cur c.w.right ++ wrTail))
      (wcfg (lbase + 4) xt yt (simTapeWL G xDone yDone xRem yRem c.w) none (encWR ws1.cur ws1.right ++ wrTail)) := by
    have hW := RunsIn.embed (full := sub) (p1 := []) (sub := writeWProg lbase (lbase + 4) tr.wd)
      (p2 := moveWProg (lbase + 4) (lbase + 30) tr.mw ++ advYProg (lbase + 30) (lbase + 38) tr.my ++
        advXProg (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx)
      (lo := lbase) (hi := lbase + 4) (lo' := lbase) (hi' := lbase + 50)
      (by simp [hsub_eq, List.append_assoc]) (fun _ h => by simp at h) (by omega) (by omega) hW_raw
    exact RunsIn.cast (by simp [encWR, List.append_assoc])
      (by simp [encWR, hws1_cur, hws1_right, List.append_assoc]) hW
  -- 2. moveWProg
  let wlRest := (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G
  obtain ⟨stM, wr1, hwr1_bl, hstM_le, hM_raw⟩ := moveWProg_run (lbase + 4) (lbase + 30) tr.mw xt yt ws1 wlRest wrTail hwrTail
  have hM_emb : RunsIn sub lbase (lbase + 50) stM
      (wcfg (lbase + 4) xt yt (simTapeWL G xDone yDone xRem yRem c.w) none (encWR ws1.cur ws1.right ++ wrTail))
      (wcfg (lbase + 30) xt yt
        (encWL (applyTrans tr c).w.left ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G)
        none (encWR (applyTrans tr c).w.cur (applyTrans tr c).w.right ++ wr1)) := by
    have hM := RunsIn.embed (full := sub) (p1 := writeWProg lbase (lbase + 4) tr.wd)
      (sub := moveWProg (lbase + 4) (lbase + 30) tr.mw)
      (p2 := advYProg (lbase + 30) (lbase + 38) tr.my ++
        advXProg (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx)
      (lo := lbase + 4) (hi := lbase + 30) (lo' := lbase) (hi' := lbase + 50)
      (by simp [hsub_eq, List.append_assoc])
      (fun u hu => by have := writeWProg_q_range lbase (lbase + 4) tr.wd u hu; omega)
      (by omega) (by omega) hM_raw
    exact RunsIn.cast (by simp [simTapeWL, wlRest, hws1_left, List.append_assoc])
      (by simp [applyTrans, ws1, wlRest, List.append_assoc]; rfl) hM
  -- 3. advYProg
  let c' := applyTrans tr c
  let yNxt := if tr.my then roAdv yDone yRem else (yDone, yRem)
  let xNxt := if tr.mx then roAdv xDone xRem else (xDone, xRem)
  let R_fin := encWR c'.w.cur c'.w.right ++ wr1
  obtain ⟨stY, hstY_le, hY_raw⟩ := advYProg_run (lbase + 30) (lbase + 38) tr.my xt yt
    (encWL c'.w.left) R_fin (nbL_encWL c'.w.left) yDone yRem ((encRO xDone xRem).reverse ++ none :: G)
  have hY_emb : RunsIn sub lbase (lbase + 50) stY
      (wcfg (lbase + 30) xt yt
        (encWL c'.w.left ++ none :: (encRO yDone yRem).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G)
        none R_fin)
      (wcfg (lbase + 38) xt yt
        (encWL c'.w.left ++ none :: (encRO yNxt.1 yNxt.2).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G)
        none R_fin) := by
    have hY := RunsIn.embed (full := sub)
      (p1 := writeWProg lbase (lbase + 4) tr.wd ++ moveWProg (lbase + 4) (lbase + 30) tr.mw)
      (sub := advYProg (lbase + 30) (lbase + 38) tr.my)
      (p2 := advXProg (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx)
      (lo := lbase + 30) (hi := lbase + 38) (lo' := lbase) (hi' := lbase + 50)
      (by simp [hsub_eq, List.append_assoc])
      (fun u hu => by
        simp only [List.mem_append] at hu
        rcases hu with hu | hu
        · have := writeWProg_q_range lbase (lbase + 4) tr.wd u hu; omega
        · have := moveWProg_q_range (lbase + 4) (lbase + 30) tr.mw u hu; omega)
      (by omega) (by omega) hY_raw
    exact RunsIn.cast (by simp [List.append_assoc]) (by simp [yNxt, List.append_assoc]) hY
  -- 4. advXProg
  obtain ⟨stX, hstX_le, hX_raw⟩ := advXProg_run (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx
    xt yt (encWL c'.w.left) R_fin (nbL_encWL c'.w.left) xDone yNxt.1 xRem yNxt.2 G
  have hX_emb : RunsIn sub lbase (lbase + 50) stX
      (wcfg (lbase + 38) xt yt
        (encWL c'.w.left ++ none :: (encRO yNxt.1 yNxt.2).reverse ++ none :: (encRO xDone xRem).reverse ++ none :: G)
        none R_fin)
      (wcfg (simTarget p base accExit rejExit c'.q) xt yt (simTapeWL G xNxt.1 yNxt.1 xNxt.2 yNxt.2 c'.w) none R_fin) := by
    have hX := RunsIn.embed (full := sub)
      (p1 := writeWProg lbase (lbase + 4) tr.wd ++ moveWProg (lbase + 4) (lbase + 30) tr.mw ++
        advYProg (lbase + 30) (lbase + 38) tr.my)
      (sub := advXProg (lbase + 38) (simTarget p base accExit rejExit tr.q') tr.mx)
      (p2 := [])
      (lo := lbase + 38) (hi := lbase + 47) (lo' := lbase) (hi' := lbase + 50)
      (by simp [hsub_eq, List.append_assoc])
      (fun u hu => by
        simp only [List.mem_append] at hu
        rcases hu with (hu | hu) | hu
        · have := writeWProg_q_range lbase (lbase + 4) tr.wd u hu; omega
        · have := moveWProg_q_range (lbase + 4) (lbase + 30) tr.mw u hu; omega
        · have := advYProg_q_range (lbase + 30) (lbase + 38) tr.my u hu; omega)
      (by omega) (by omega) hX_raw
    exact RunsIn.cast rfl (by simp [c', applyTrans, simTapeWL, xNxt, List.append_assoc]) hX
  have hs1 := RunsIn.trans hW_emb hM_emb
  have hs2 := RunsIn.trans hs1 hY_emb
  have hs3 := RunsIn.trans hs2 hX_emb
  refine ⟨_, wr1, hwr1_bl, ?_, hs3⟩
  have hws1_L : ws1.left.length = c.w.left.length := by rw [hws1_left]
  have hws1_R : ws1.right.length = c.w.right.length := by rw [hws1_right]
  have hcwL : c'.w.left.length ≤ c.w.left.length + 1 := by
    have := moveTape_left_len_le tr.mw ws1
    change c'.w.left.length ≤ ws1.left.length + 1 at this
    omega
  have hyNxt : yNxt.1 + yNxt.2.length ≤ yDone + yRem.length + 1 := by
    cases hmy : tr.my
    · simp [yNxt, hmy]
    · simp only [yNxt, hmy]; exact roTotal_adv yDone yRem
  simp only [encWL_len, encRO_len] at hstM_le hstY_le hstX_le
  rw [hws1_R] at hstM_le
  omega

private theorem simStateProg_step_aux (p : Program) (base accExit rejExit : Nat)
    (c : Config) (_hq : c.q < numStates p)
    (xt yt : Tape) (G : List Sym) (xDone yDone : Nat) (xRem yRem : List Bool)
    (hx : ROSim c.x xDone xRem) (hy : ROSim c.y yDone yRem)
    (wrTail : List Sym) (hwrTail : blL wrTail) :
    (firstMatch p c = none →
      ∃ steps,
        steps ≤ 8 * c.w.left.length + 4 * (xDone + xRem.length) + 8 * (yDone + yRem.length) + 25 ∧
        RunsIn (simStateProg p base accExit rejExit c.q) (stateEntry base c.q) (stateEntry base c.q + simSlotW) steps
          (wcfg (stateEntry base c.q) xt yt (simTapeWL G xDone yDone xRem yRem c.w) none (encWR c.w.cur c.w.right ++ wrTail))
          (wcfg (if c.q == 1 then accExit else rejExit) xt yt
            (simTapeWL G xDone yDone xRem yRem c.w) none (encWR c.w.cur c.w.right ++ wrTail))) ∧
    (∀ tr, firstMatch p c = some tr →
      let c' := applyTrans tr c
      let xNxt := if tr.mx then roAdv xDone xRem else (xDone, xRem)
      let yNxt := if tr.my then roAdv yDone yRem else (yDone, yRem)
      ∃ steps wr',
        blL wr' ∧
        steps ≤ 16 * c.w.left.length + 4 * c.w.right.length +
          8 * (xDone + xRem.length) + 16 * (yDone + yRem.length) + 80 ∧
        RunsIn (simStateProg p base accExit rejExit c.q) (stateEntry base c.q) (stateEntry base c.q + simSlotW) steps
          (wcfg (stateEntry base c.q) xt yt (simTapeWL G xDone yDone xRem yRem c.w) none (encWR c.w.cur c.w.right ++ wrTail))
          (wcfg (simTarget p base accExit rejExit c'.q) xt yt (simTapeWL G xNxt.1 yNxt.1 xNxt.2 yNxt.2 c'.w) none
            (encWR c'.w.cur c'.w.right ++ wr'))) := by
  let sb := stateEntry base c.q
  let idxD := idxOfSym c.w.cur
  let idxB := idxOfSym c.y.cur
  let idxA := idxOfSym c.x.cur
  have hidxD : idxD < 3 := idxOfSym_lt _
  have hidxB : idxB < 3 := idxOfSym_lt _
  have hidxA : idxA < 3 := idxOfSym_lt _
  let yb := yBranchEntry base c.q idxD
  let xb := xBranchEntry base c.q idxD idxB
  let lb := leafEntry base c.q idxD idxB idxA
  let WL := simTapeWL G xDone yDone xRem yRem c.w
  let Rtot := encWR c.w.cur c.w.right ++ wrTail
  let yProg := simYBranchProg p base accExit rejExit c.q idxD
  let stateP := simStateProg p base accExit rejExit c.q
  -- A. readWCurProg
  have hW_raw := readWCurProg_run sb (fun d => yBranchEntry base c.q (idxOfSym d)) xt yt
    WL (c.w.right.flatMap encSym ++ wrTail) c.w.cur
  have hW_emb : RunsIn stateP sb (sb + simSlotW) 4
      (wcfg sb xt yt WL none Rtot) (wcfg yb xt yt WL none Rtot) := by
    have hW := RunsIn.embed (full := stateP)
      (p1 := []) (sub := readWCurProg sb (fun d => yBranchEntry base c.q (idxOfSym d)))
      (p2 := (List.range 3).flatMap (fun i => simYBranchProg p base accExit rejExit c.q i))
      (lo := sb) (hi := sb + 7) (lo' := sb) (hi' := sb + simSlotW)
      (by simp [stateP, simStateProg, sb]) (fun _ h => by simp at h)
      (by omega) (by simp [simSlotW]) hW_raw
    exact RunsIn.cast (by simp [Rtot, encWR, List.append_assoc])
      (by simp [yb, idxD, Rtot, encWR, List.append_assoc]) hW
  -- B. readYCurProg
  obtain ⟨stY, hstY_le, hY_raw⟩ := readYCurProg_run yb (fun b => xBranchEntry base c.q idxD (idxOfSym b)) xt yt
    (encWL c.w.left) Rtot (nbL_encWL c.w.left) yDone yRem ((encRO xDone xRem).reverse ++ none :: G)
  have hY_emb : RunsIn yProg yb (yb + 530) stY
      (wcfg yb xt yt WL none Rtot) (wcfg xb xt yt WL none Rtot) := by
    have hY := RunsIn.embed (full := yProg)
      (p1 := []) (sub := readYCurProg yb (fun b => xBranchEntry base c.q idxD (idxOfSym b)))
      (p2 := (List.range 3).flatMap (fun idxB' =>
        readXCurProg (xBranchEntry base c.q idxD idxB') (fun a => leafEntry base c.q idxD idxB' (idxOfSym a)) ++
        (List.range 3).flatMap (fun idxA' =>
          simLeafProg p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx idxB') (symOfIdx idxD)
            (leafEntry base c.q idxD idxB' idxA'))))
      (lo := yb) (hi := yb + 11) (lo' := yb) (hi' := yb + 530)
      (by simp [yProg, simYBranchProg, yb]) (fun _ h => by simp at h)
      (by omega) (by omega) hY_raw
    exact RunsIn.cast (by simp [WL, simTapeWL, List.append_assoc])
      (by simp [xb, idxB, hy.1, WL, simTapeWL, List.append_assoc]) hY
  -- C. readXCurProg
  obtain ⟨stX, hstX_le, hX_raw⟩ := readXCurProg_run xb (fun a => leafEntry base c.q idxD idxB (idxOfSym a)) xt yt
    (encWL c.w.left) Rtot (nbL_encWL c.w.left) xDone yDone xRem yRem G
  have hX_emb : RunsIn yProg yb (yb + 530) stX
      (wcfg xb xt yt WL none Rtot) (wcfg lb xt yt WL none Rtot) := by
    let xBranchFn := fun idxB' =>
      readXCurProg (xBranchEntry base c.q idxD idxB') (fun a => leafEntry base c.q idxD idxB' (idxOfSym a)) ++
      (List.range 3).flatMap (fun idxA' =>
        simLeafProg p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx idxB') (symOfIdx idxD)
          (leafEntry base c.q idxD idxB' idxA'))
    have hX_sub : RunsIn (xBranchFn idxB) xb (xb + 170) stX
        (wcfg xb xt yt WL none Rtot) (wcfg lb xt yt WL none Rtot) := by
      have hm := RunsIn.embed (full := xBranchFn idxB)
        (p1 := []) (sub := readXCurProg xb (fun a => leafEntry base c.q idxD idxB (idxOfSym a)))
        (p2 := (List.range 3).flatMap (fun idxA' =>
          simLeafProg p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx idxB) (symOfIdx idxD)
            (leafEntry base c.q idxD idxB idxA')))
        (lo := xb) (hi := xb + 14) (lo' := xb) (hi' := xb + 170)
        (by simp [xBranchFn, xb]) (fun _ h => by simp at h) (by omega) (by omega) hX_raw
      exact RunsIn.cast (by simp [WL, simTapeWL, List.append_assoc])
        (by simp [lb, idxA, hx.1, WL, simTapeWL, List.append_assoc]) hm
    have hX_rng := RunsIn.embed_range (hi_idx := hidxB) (f := xBranchFn)
      (lo := xb) (lo' := yb + 11) (hi := xb + 170) (hi' := yb + 530)
      (fun j hj t ht => by
        simp only [xBranchFn, List.mem_append] at ht
        rcases ht with ht | ht
        · have := readXCurProg_q_range (xBranchEntry base c.q idxD j) _ t ht
          simp only [xb, xBranchEntry] at this ⊢; omega
        · simp only [List.mem_flatMap, List.mem_range] at ht
          rcases ht with ⟨idxA', hidxA', htA⟩
          have := simLeafProg_q_range p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx j) (symOfIdx idxD)
            (leafEntry base c.q idxD j idxA') t htA
          simp only [xb, leafEntry, xBranchEntry] at this ⊢; omega)
      (by simp only [yb, xb, xBranchEntry]; omega) (by simp only [yb, xb, xBranchEntry]; omega) hX_sub
    exact RunsIn.embed (full := yProg)
      (p1 := readYCurProg yb (fun b => xBranchEntry base c.q idxD (idxOfSym b)))
      (sub := (List.range 3).flatMap xBranchFn) (p2 := [])
      (lo := yb + 11) (hi := yb + 530) (lo' := yb) (hi' := yb + 530)
      (by simp [yProg, simYBranchProg, xBranchFn, yb, List.append_assoc])
      (fun u hu => by have := readYCurProg_q_range yb _ u hu; omega)
      (by omega) (by omega) hX_rng
  -- Helper: embed leaf into yProg -> stateP
  have embLeaf : ∀ {m cEnd},
      RunsIn (simLeafProg p base accExit rejExit c.q c.x.cur c.y.cur c.w.cur lb) lb (lb + 50) m
        (wcfg lb xt yt WL none Rtot) cEnd →
      RunsIn stateP sb (sb + simSlotW) (4 + stY + stX + m)
        (wcfg sb xt yt WL none Rtot) cEnd := by
    intro m cEnd hLeaf
    let leafFn := fun idxA' =>
      simLeafProg p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx idxB) (symOfIdx idxD)
        (leafEntry base c.q idxD idxB idxA')
    have hL_cast : RunsIn (leafFn idxA) lb (lb + 50) m (wcfg lb xt yt WL none Rtot) cEnd := by
      simpa [leafFn, idxA, idxB, idxD, symOfIdx_idxOfSym, lb] using hLeaf
    have hL_rng := RunsIn.embed_range (hi_idx := hidxA) (f := leafFn)
      (lo := lb) (lo' := xb + 14) (hi := lb + 50) (hi' := xb + 170)
      (fun j hj t ht => by
        have := simLeafProg_q_range p base accExit rejExit c.q (symOfIdx j) (symOfIdx idxB) (symOfIdx idxD)
          (leafEntry base c.q idxD idxB j) t ht
        simp only [lb, leafEntry] at this ⊢; omega)
      (by simp only [xb, lb, leafEntry]; omega) (by simp only [xb, lb, leafEntry]; omega) hL_cast
    let xBranchFn := fun idxB' =>
      readXCurProg (xBranchEntry base c.q idxD idxB') (fun a => leafEntry base c.q idxD idxB' (idxOfSym a)) ++
      (List.range 3).flatMap (fun idxA' =>
        simLeafProg p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx idxB') (symOfIdx idxD)
          (leafEntry base c.q idxD idxB' idxA'))
    have hL_in_xb : RunsIn (xBranchFn idxB) xb (xb + 170) m (wcfg lb xt yt WL none Rtot) cEnd :=
      RunsIn.embed (full := xBranchFn idxB)
        (p1 := readXCurProg xb (fun a => leafEntry base c.q idxD idxB (idxOfSym a)))
        (sub := (List.range 3).flatMap leafFn) (p2 := [])
        (lo := xb + 14) (hi := xb + 170) (lo' := xb) (hi' := xb + 170)
        (by simp [xBranchFn, leafFn, xb, List.append_assoc])
        (fun u hu => by have := readXCurProg_q_range xb _ u hu; omega)
        (by omega) (by omega) hL_rng
    have hL_in_xrng := RunsIn.embed_range (hi_idx := hidxB) (f := xBranchFn)
      (lo := xb) (lo' := yb + 11) (hi := xb + 170) (hi' := yb + 530)
      (fun j hj t ht => by
        simp only [xBranchFn, List.mem_append] at ht
        rcases ht with ht | ht
        · have := readXCurProg_q_range (xBranchEntry base c.q idxD j) _ t ht
          simp only [xb, xBranchEntry] at this ⊢; omega
        · simp only [List.mem_flatMap, List.mem_range] at ht
          rcases ht with ⟨idxA', hidxA', htA⟩
          have := simLeafProg_q_range p base accExit rejExit c.q (symOfIdx idxA') (symOfIdx j) (symOfIdx idxD)
            (leafEntry base c.q idxD j idxA') t htA
          simp only [xb, leafEntry, xBranchEntry] at this ⊢; omega)
      (by simp only [yb, xb, xBranchEntry]; omega) (by simp only [yb, xb, xBranchEntry]; omega) hL_in_xb
    have hL_in_y : RunsIn yProg yb (yb + 530) m (wcfg lb xt yt WL none Rtot) cEnd :=
      RunsIn.embed (full := yProg)
        (p1 := readYCurProg yb (fun b => xBranchEntry base c.q idxD (idxOfSym b)))
        (sub := (List.range 3).flatMap xBranchFn) (p2 := [])
        (lo := yb + 11) (hi := yb + 530) (lo' := yb) (hi' := yb + 530)
        (by simp [yProg, simYBranchProg, xBranchFn, yb, List.append_assoc])
        (fun u hu => by have := readYCurProg_q_range yb _ u hu; omega)
        (by omega) (by omega) hL_in_xrng
    have hYX : RunsIn yProg yb (yb + 530) (stY + stX + m) (wcfg yb xt yt WL none Rtot) cEnd :=
      RunsIn.trans (RunsIn.trans hY_emb hX_emb) hL_in_y
    have hYX_rng := RunsIn.embed_range (hi_idx := hidxD)
      (f := fun idxD' => simYBranchProg p base accExit rejExit c.q idxD')
      (lo := yb) (lo' := sb + 7) (hi := yb + 530) (hi' := sb + simSlotW)
      (fun j hj t ht => by
        have := simYBranchProg_q_range p base accExit rejExit c.q j t ht
        simp only [yb, yBranchEntry] at this ⊢; omega)
      (by simp only [sb, yb, yBranchEntry]; omega) (by simp only [sb, yb, yBranchEntry, simSlotW]; omega) hYX
    have hYX_state : RunsIn stateP sb (sb + simSlotW) (stY + stX + m) (wcfg yb xt yt WL none Rtot) cEnd :=
      RunsIn.embed (full := stateP)
        (p1 := readWCurProg sb (fun d => yBranchEntry base c.q (idxOfSym d)))
        (sub := (List.range 3).flatMap (fun idxD' => simYBranchProg p base accExit rejExit c.q idxD'))
        (p2 := [])
        (lo := sb + 7) (hi := sb + simSlotW) (lo' := sb) (hi' := sb + simSlotW)
        (by simp [stateP, simStateProg, sb, List.append_assoc])
        (fun u hu => by have := readWCurProg_q_range sb _ u hu; omega)
        (by omega) (by omega) hYX_rng
    have htot := RunsIn.trans hW_emb hYX_state
    simpa [Nat.add_assoc] using htot
  constructor
  · intro hfm
    have hfmSym : firstMatchSym p c.q c.x.cur c.y.cur c.w.cur = none := by
      rw [firstMatchSym_eq]; exact hfm
    have hleaf := simLeafProg_halt_run p base accExit rejExit c.q c.x.cur c.y.cur c.w.cur lb hfmSym xt yt WL Rtot
    have hfull := embLeaf hleaf
    refine ⟨_, ?_, hfull⟩
    simp only [encWL_len, encRO_len] at hstY_le hstX_le
    omega
  · intro tr hfm
    have hfmSym : firstMatchSym p c.q c.x.cur c.y.cur c.w.cur = some tr := by
      rw [firstMatchSym_eq]; exact hfm
    obtain ⟨stL, wr', hwr'_bl, hstL_le, hleaf⟩ := simLeafProg_step_run p base accExit rejExit c tr hfmSym
      lb xt yt G xDone yDone xRem yRem hx hy wrTail hwrTail
    have hfull := embLeaf hleaf
    refine ⟨_, wr', hwr'_bl, ?_, hfull⟩
    simp only [encWL_len, encRO_len] at hstY_le hstX_le
    omega

def simBound (k M : Nat) : Nat := (k + 1) * (64 * (M + 4 * k) + 80)

private theorem simWorkProg_run_aux (p : Program) (base accExit rejExit : Nat)
    (k : Nat) (c : Config) (hHalted : Halted p (run p k c))
    (xt yt : Tape) (G : List Sym) (xDone yDone : Nat) (xRem yRem : List Bool)
    (hx : ROSim c.x xDone xRem) (hy : ROSim c.y yDone yRem)
    (wrTail : List Sym) (hwrTail : blL wrTail) :
    ∃ steps xD yD xR yR ws_end wr',
      blL wr' ∧
      steps ≤ simBound k (c.w.left.length + c.w.right.length + (xDone + xRem.length) + (yDone + yRem.length)) ∧
      RunsIn (simWorkProg p base accExit rejExit) base (base + numStates p * simSlotW) steps
        (wcfg (simTarget p base accExit rejExit c.q) xt yt (simTapeWL G xDone yDone xRem yRem c.w) none
          (encWR c.w.cur c.w.right ++ wrTail))
        (wcfg (if (run p k c).q == 1 then accExit else rejExit) xt yt
          (simTapeWL G xD yD xR yR ws_end) none (encWR ws_end.cur ws_end.right ++ wr')) := by
  induction k generalizing c xDone yDone xRem yRem wrTail with
  | zero =>
      have hfm : firstMatch p c = none := hHalted
      have hrun0 : run p 0 c = c := rfl
      by_cases hq : c.q < numStates p
      · obtain ⟨hnone, _⟩ := simStateProg_step_aux p base accExit rejExit c hq xt yt G
          xDone yDone xRem yRem hx hy wrTail hwrTail
        obtain ⟨st, hst_le, hrun_st⟩ := hnone hfm
        have hemb := RunsIn.embed_range (hi_idx := hq) (f := simStateProg p base accExit rejExit)
          (lo := stateEntry base c.q) (lo' := base)
          (hi := stateEntry base c.q + simSlotW) (hi' := base + numStates p * simSlotW)
          (fun j hj t ht => by
            have := simStateProg_q_range p base accExit rejExit j t ht
            simp only [stateEntry] at this ⊢
            have hle : (j + 1) * simSlotW ≤ c.q * simSlotW := Nat.mul_le_mul_right simSlotW hj
            have hstep : j * simSlotW + simSlotW = (j + 1) * simSlotW := by rw [Nat.succ_mul]
            omega)
          (by simp [stateEntry])
          (by
            simp only [stateEntry]
            have hle : (c.q + 1) * simSlotW ≤ numStates p * simSlotW := Nat.mul_le_mul_right simSlotW hq
            have hstep : c.q * simSlotW + simSlotW = (c.q + 1) * simSlotW := by rw [Nat.succ_mul]
            omega)
          hrun_st
        refine ⟨st, xDone, yDone, xRem, yRem, c.w, wrTail, hwrTail, ?_, ?_⟩
        · simp only [simBound]; omega
        · exact RunsIn.cast (by simp [simTarget, hq]) (by simp [hrun0]) hemb
      · refine ⟨0, xDone, yDone, xRem, yRem, c.w, wrTail, hwrTail, by simp [simBound], ?_⟩
        rw [show simTarget p base accExit rejExit c.q = if c.q == 1 then accExit else rejExit by simp [simTarget, hq], hrun0]
        exact RunsIn.zero _
  | succ k ih =>
      cases hfm : firstMatch p c with
      | none =>
          have hrun_eq : run p (k + 1) c = c := run_of_firstMatch_none hfm (k + 1)
          by_cases hq : c.q < numStates p
          · obtain ⟨hnone, _⟩ := simStateProg_step_aux p base accExit rejExit c hq xt yt G
              xDone yDone xRem yRem hx hy wrTail hwrTail
            obtain ⟨st, hst_le, hrun_st⟩ := hnone hfm
            have hemb := RunsIn.embed_range (hi_idx := hq) (f := simStateProg p base accExit rejExit)
              (lo := stateEntry base c.q) (lo' := base)
              (hi := stateEntry base c.q + simSlotW) (hi' := base + numStates p * simSlotW)
              (fun j hj t ht => by
                have := simStateProg_q_range p base accExit rejExit j t ht
                simp only [stateEntry] at this ⊢
                have hle : (j + 1) * simSlotW ≤ c.q * simSlotW := Nat.mul_le_mul_right simSlotW hj
                have hstep : j * simSlotW + simSlotW = (j + 1) * simSlotW := by rw [Nat.succ_mul]
                omega)
              (by simp [stateEntry])
              (by
                simp only [stateEntry]
                have hle : (c.q + 1) * simSlotW ≤ numStates p * simSlotW := Nat.mul_le_mul_right simSlotW hq
                have hstep : c.q * simSlotW + simSlotW = (c.q + 1) * simSlotW := by rw [Nat.succ_mul]
                omega)
              hrun_st
            refine ⟨st, xDone, yDone, xRem, yRem, c.w, wrTail, hwrTail, ?_, ?_⟩
            · let M := c.w.left.length + c.w.right.length + (xDone + xRem.length) + (yDone + yRem.length)
              have h1 : 64 * (M + 4 * (k + 1)) + 80 ≤ (k + 1 + 1) * (64 * (M + 4 * (k + 1)) + 80) :=
                Nat.le_mul_of_pos_left _ (by omega)
              simp only [simBound]; dsimp only [M] at h1; omega
            · exact RunsIn.cast (by simp [simTarget, hq]) (by simp [hrun_eq]) hemb
          · refine ⟨0, xDone, yDone, xRem, yRem, c.w, wrTail, hwrTail, by simp [simBound], ?_⟩
            rw [show simTarget p base accExit rejExit c.q = if c.q == 1 then accExit else rejExit by simp [simTarget, hq], hrun_eq]
            exact RunsIn.zero _
      | some tr =>
          have hq : c.q < numStates p := by
            rcases Nat.lt_or_ge c.q (numStates p) with hq | hge
            · exact hq
            · rw [firstMatch_none_of_ge_numStates hge] at hfm; cases hfm
          obtain ⟨_, hsome⟩ := simStateProg_step_aux p base accExit rejExit c hq xt yt G
            xDone yDone xRem yRem hx hy wrTail hwrTail
          obtain ⟨st1, wr1, hwr1_bl, hst1_le, hrun1⟩ := hsome tr hfm
          have hrun1_emb := RunsIn.embed_range (hi_idx := hq) (f := simStateProg p base accExit rejExit)
            (lo := stateEntry base c.q) (lo' := base)
            (hi := stateEntry base c.q + simSlotW) (hi' := base + numStates p * simSlotW)
            (fun j hj t ht => by
              have := simStateProg_q_range p base accExit rejExit j t ht
              simp only [stateEntry] at this ⊢
              have hle : (j + 1) * simSlotW ≤ c.q * simSlotW := Nat.mul_le_mul_right simSlotW hj
              have hstep : j * simSlotW + simSlotW = (j + 1) * simSlotW := by rw [Nat.succ_mul]
              omega)
            (by simp [stateEntry])
            (by
              simp only [stateEntry]
              have hle : (c.q + 1) * simSlotW ≤ numStates p * simSlotW := Nat.mul_le_mul_right simSlotW hq
              have hstep : c.q * simSlotW + simSlotW = (c.q + 1) * simSlotW := by rw [Nat.succ_mul]
              omega)
            hrun1
          let c' := applyTrans tr c
          let xNxt := if tr.mx then roAdv xDone xRem else (xDone, xRem)
          let yNxt := if tr.my then roAdv yDone yRem else (yDone, yRem)
          have hstep_c : step p c = c' := by simp [step, hfm, c']
          have hHalted' : Halted p (run p k c') := by
            simpa [Halted, run_step_comm, hstep_c] using hHalted
          have hx' : ROSim c'.x xNxt.1 xNxt.2 := by
            cases hmx : tr.mx
            · simpa [c', applyTrans, xNxt, hmx] using hx
            · simpa [c', applyTrans, xNxt, hmx] using roSim_rightMove hx
          have hy' : ROSim c'.y yNxt.1 yNxt.2 := by
            cases hmy : tr.my
            · simpa [c', applyTrans, yNxt, hmy] using hy
            · simpa [c', applyTrans, yNxt, hmy] using roSim_rightMove hy
          obtain ⟨st2, xD, yD, xR, yR, ws_end, wr', hwr'_bl, hst2_le, hrun2⟩ :=
            ih c' hHalted' xNxt.1 yNxt.1 xNxt.2 yNxt.2 hx' hy' wr1 hwr1_bl
          have htot := RunsIn.trans hrun1_emb hrun2
          have hc'L : c'.w.left.length ≤ c.w.left.length + 1 := by
            let ws' := match tr.wd with | none => c.w | some s => writeCell s c.w
            have h1 := moveTape_left_len_le tr.mw ws'
            have h2 : ws'.left.length = c.w.left.length := by
              cases hwd : tr.wd <;> simp [ws', writeCell, hwd]
            change c'.w.left.length ≤ ws'.left.length + 1 at h1
            omega
          have hc'R : c'.w.right.length ≤ c.w.right.length + 1 := by
            let ws' := match tr.wd with | none => c.w | some s => writeCell s c.w
            have h1 := moveTape_right_len_le tr.mw ws'
            have h2 : ws'.right.length = c.w.right.length := by
              cases hwd : tr.wd <;> simp [ws', writeCell, hwd]
            change c'.w.right.length ≤ ws'.right.length + 1 at h1
            omega
          have hxNxt_le : xNxt.1 + xNxt.2.length ≤ xDone + xRem.length + 1 := by
            cases hmx : tr.mx
            · simp [xNxt, hmx]
            · simp only [xNxt, hmx]; exact roTotal_adv xDone xRem
          have hyNxt_le : yNxt.1 + yNxt.2.length ≤ yDone + yRem.length + 1 := by
            cases hmy : tr.my
            · simp [yNxt, hmy]
            · simp only [yNxt, hmy]; exact roTotal_adv yDone yRem
          let M := c.w.left.length + c.w.right.length + (xDone + xRem.length) + (yDone + yRem.length)
          let M' := c'.w.left.length + c'.w.right.length + (xNxt.1 + xNxt.2.length) + (yNxt.1 + yNxt.2.length)
          have hM' : M' ≤ M + 4 := by omega
          have hB1 : st1 ≤ 64 * (M + 4 * (k + 1)) + 80 := by
            have : st1 ≤ 16 * M + 80 := by omega
            omega
          have hB2 : st2 ≤ (k + 1) * (64 * (M + 4 * (k + 1)) + 80) := by
            have hle_arg : M' + 4 * k ≤ M + 4 * (k + 1) := by omega
            have hle_inn : 64 * (M' + 4 * k) + 80 ≤ 64 * (M + 4 * (k + 1)) + 80 := by omega
            exact Nat.le_trans hst2_le (Nat.mul_le_mul_left (k + 1) hle_inn)
          have hsum_le : st1 + st2 ≤ simBound (k + 1) M := by
            simp only [simBound]
            have hmul : (k + 1 + 1) * (64 * (M + 4 * (k + 1)) + 80) =
                (64 * (M + 4 * (k + 1)) + 80) + (k + 1) * (64 * (M + 4 * (k + 1)) + 80) := by
              rw [Nat.succ_mul, Nat.add_comm]
            omega
          refine ⟨st1 + st2, xD, yD, xR, yR, ws_end, wr', hwr'_bl, hsum_le, ?_⟩
          exact RunsIn.cast (by simp [simTarget, hq]) (by simp [run_step_comm, hstep_c, c']) htot

theorem simTapeWL_init (G : List Sym) (x y : List Bool) :
    simTapeWL G 0 0 x y (ofStr []) = none :: (encRO 0 y).reverse ++ none :: (encRO 0 x).reverse ++ none :: G :=
  rfl

theorem simWorkProg_run (p : Program) (base accExit rejExit : Nat)
    (t : Nat) (x y : List Bool) (hHalted : Halted p (run p t (initConfig x y)))
    (xt yt : Tape) (G : List Sym) (wr0 : List Sym) (hwr0 : blL wr0) :
    ∃ steps xD yD xR yR ws_end wr',
      blL wr' ∧
      steps ≤ simBound t (x.length + y.length) ∧
      RunsIn (simWorkProg p base accExit rejExit) base (base + numStates p * simSlotW) steps
        (wcfg (stateEntry base 0) xt yt
          (simTapeWL G 0 0 x y (ofStr [])) none (encWR (ofStr [] : Tape).cur (ofStr [] : Tape).right ++ wr0))
        (wcfg (if (run p t (initConfig x y)).q == 1 then accExit else rejExit) xt yt
          (simTapeWL G xD yD xR yR ws_end) none (encWR ws_end.cur ws_end.right ++ wr')) := by
  have hpos := numStates_pos p
  have h0 : 0 < numStates p := by omega
  obtain ⟨steps, xD, yD, xR, yR, ws_end, wr', hwr'_bl, hle, hrun⟩ :=
    simWorkProg_run_aux p base accExit rejExit t (initConfig x y) hHalted xt yt G 0 0 x y
      (roSim_ofStr x) (roSim_ofStr y) wr0 hwr0
  refine ⟨steps, xD, yD, xR, yR, ws_end, wr', hwr'_bl, ?_, ?_⟩
  · simpa [initConfig, ofStr] using hle
  · simpa [simTarget, h0, initConfig] using hrun

-- ═══════════════════ 3. Poly 封閉與 `L_pad` 屬於 NP ═══════════════════

-- ── 3A. `Poly` 基本封閉性質與 `simBound` 多項式性 ──────────────────────

theorem poly_le {f g : Nat → Nat} (hg : Poly g) (hle : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨c, k, hc⟩ := hg
  exact ⟨c, k, fun n => Nat.le_trans (hle n) (hc n)⟩

theorem poly_id : Poly (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

theorem poly_add {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨2 * (c1 + c2), max k1 k2, fun n => ?_⟩
  have hf1 := h1 n
  have hg1 := h2 n
  cases n with
  | zero =>
      have hk1 : 0 ^ k1 ≤ 1 := by cases k1 <;> simp
      have hk2 : 0 ^ k2 ≤ 1 := by cases k2 <;> simp
      have hm1 : c1 * 0 ^ k1 ≤ c1 := by simpa using Nat.mul_le_mul_left c1 hk1
      have hm2 : c2 * 0 ^ k2 ≤ c2 := by simpa using Nat.mul_le_mul_left c2 hk2
      calc (fun n => f n + g n) 0 ≤ 2 * (c1 + c2) := by dsimp; omega
        _ ≤ 2 * (c1 + c2) * 0 ^ max k1 k2 + 2 * (c1 + c2) := Nat.le_add_left _ _
  | succ m =>
      let P := (m + 1) ^ max k1 k2
      have hp1 : (m + 1) ^ k1 ≤ P :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_max_left _ _)
      have hp2 : (m + 1) ^ k2 ≤ P :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_max_right _ _)
      have hm1 := Nat.mul_le_mul_left c1 hp1
      have hm2 := Nat.mul_le_mul_left c2 hp2
      have hc1p : c1 ≤ c1 * P :=
        Nat.le_mul_of_pos_right c1 (Nat.one_le_pow _ _ (Nat.succ_pos m))
      have hc2p : c2 ≤ c2 * P :=
        Nat.le_mul_of_pos_right c2 (Nat.one_le_pow _ _ (Nat.succ_pos m))
      have hdist : 2 * (c1 + c2) * P = 2 * (c1 * P) + 2 * (c2 * P) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 c1 P, Nat.mul_assoc 2 c2 P]
      change f (m + 1) + g (m + 1) ≤ 2 * (c1 + c2) * P + 2 * (c1 + c2)
      omega

theorem poly_mul {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨4 * c1 * c2, k1 + k2, fun n => ?_⟩
  have hf1 := h1 n
  have hg1 := h2 n
  cases n with
  | zero =>
      have hk1 : 0 ^ k1 ≤ 1 := by cases k1 <;> simp
      have hk2 : 0 ^ k2 ≤ 1 := by cases k2 <;> simp
      have hm1 : c1 * 0 ^ k1 ≤ c1 := by simpa using Nat.mul_le_mul_left c1 hk1
      have hm2 : c2 * 0 ^ k2 ≤ c2 := by simpa using Nat.mul_le_mul_left c2 hk2
      have hmul : f 0 * g 0 ≤ (2 * c1) * (2 * c2) := Nat.mul_le_mul (by omega) (by omega)
      have heq : 2 * c1 * (2 * c2) = 4 * c1 * c2 := by
        calc 2 * c1 * (2 * c2) = 2 * 2 * c1 * c2 := by ac_rfl
          _ = 4 * c1 * c2 := by simp [Nat.mul_assoc]
      have hz_nonneg : 0 ≤ 4 * c1 * c2 * 0 ^ (k1 + k2) := Nat.zero_le _
      calc f 0 * g 0 ≤ 4 * c1 * c2 := by rw [← heq]; exact hmul
        _ ≤ 4 * c1 * c2 * 0 ^ (k1 + k2) + 4 * c1 * c2 := Nat.le_add_left _ _
  | succ m =>
      have hc1p : c1 ≤ c1 * (m + 1) ^ k1 :=
        Nat.le_mul_of_pos_right c1 (Nat.one_le_pow _ _ (Nat.succ_pos m))
      have hc2p : c2 ≤ c2 * (m + 1) ^ k2 :=
        Nat.le_mul_of_pos_right c2 (Nat.one_le_pow _ _ (Nat.succ_pos m))
      have hmul : f (m + 1) * g (m + 1) ≤ (2 * (c1 * (m + 1) ^ k1)) * (2 * (c2 * (m + 1) ^ k2)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have heq : (2 * (c1 * (m + 1) ^ k1)) * (2 * (c2 * (m + 1) ^ k2)) =
          4 * c1 * c2 * (m + 1) ^ (k1 + k2) := by
        rw [Nat.pow_add]
        have : ∀ a b d e : Nat, (2 * (a * d)) * (2 * (b * e)) = 4 * a * b * (d * e) := fun a b d e => by
          calc (2 * (a * d)) * (2 * (b * e))
              = 2 * a * d * 2 * b * e := by simp [Nat.mul_assoc]
            _ = 2 * 2 * a * b * (d * e) := by ac_rfl
            _ = 4 * a * b * (d * e) := by simp [Nat.mul_assoc]
        exact this c1 c2 ((m + 1) ^ k1) ((m + 1) ^ k2)
      calc f (m + 1) * g (m + 1) ≤ 4 * c1 * c2 * (m + 1) ^ (k1 + k2) := by rw [← heq]; exact hmul
        _ ≤ 4 * c1 * c2 * (m + 1) ^ (k1 + k2) + 4 * c1 * c2 := Nat.le_add_right _ _

theorem poly_pow_const (k : Nat) : Poly (fun n => n ^ k) :=
  ⟨1, k, fun n => by simp⟩

theorem poly_const_mul (a : Nat) {f : Nat → Nat} (hf : Poly f) : Poly (fun n => a * f n) :=
  poly_mul (poly_const a) hf

theorem poly_simBound {T : Nat → Nat} (hT : Poly T) : Poly (fun n => simBound (T n) n) := by
  unfold simBound
  exact poly_mul (poly_add_const hT 1)
    (poly_add_const (poly_const_mul 64 (poly_add poly_id (poly_const_mul 4 hT))) 80)

private theorem polyB_mono (c k : Nat) {a b : Nat} (h : a ≤ b) : polyB c k a ≤ polyB c k b := by
  simp only [polyB]
  have hp : a ^ k ≤ b ^ k := Nat.pow_le_pow_left h k
  have hm := Nat.mul_le_mul_left c hp
  omega

private theorem simBound_mono {k1 k2 M1 M2 : Nat} (hk : k1 ≤ k2) (hM : M1 ≤ M2) :
    simBound k1 M1 ≤ simBound k2 M2 := by
  simp only [simBound]
  have h1 : k1 + 1 ≤ k2 + 1 := by omega
  have h2 : 64 * (M1 + 4 * k1) + 80 ≤ 64 * (M2 + 4 * k2) + 80 := by omega
  exact Nat.mul_le_mul h1 h2

-- ── 3B. 無歧義封裝編碼 `padEnc` 與封裝語言 `L_pad` ──────────────────────

def encBits : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: encBits bs

def padEnc (x y : List Bool) (m : Nat) : List Bool :=
  encBits x ++ [false, false] ++ encBits y ++ [false, false] ++ List.replicate m false

theorem encBits_len (bs : List Bool) : (encBits bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b r ih => simp [encBits, ih]; omega

theorem padEnc_len (x y : List Bool) (m : Nat) :
    (padEnc x y m).length = 2 * x.length + 2 * y.length + m + 4 := by
  simp [padEnc, encBits_len, List.length_replicate]
  omega

theorem encBits_sep_inj : ∀ x1 x2 r1 r2 : List Bool,
    encBits x1 ++ ([false, false] ++ r1) = encBits x2 ++ ([false, false] ++ r2) →
    x1 = x2 ∧ r1 = r2
  | [], [], r1, r2, h => by simp [encBits] at h; exact ⟨rfl, h⟩
  | [], _ :: _, r1, r2, h => by simp [encBits] at h
  | _ :: _, [], r1, r2, h => by simp [encBits] at h
  | b1 :: x1, b2 :: x2, r1, r2, h => by
      simp only [encBits, List.cons_append] at h
      injection h with _ h1
      injection h1 with hb h2
      obtain ⟨hx, hr⟩ := encBits_sep_inj x1 x2 r1 r2 h2
      exact ⟨by rw [hb, hx], hr⟩

theorem padEnc_inj {x1 x2 y1 y2 : List Bool} {m1 m2 : Nat}
    (h : padEnc x1 y1 m1 = padEnc x2 y2 m2) : x1 = x2 ∧ y1 = y2 ∧ m1 = m2 := by
  unfold padEnc at h
  simp only [List.append_assoc] at h
  obtain ⟨hx, hrest1⟩ := encBits_sep_inj x1 x2 _ _ h
  obtain ⟨hy, hrest2⟩ := encBits_sep_inj y1 y2 _ _ hrest1
  have hlen : (List.replicate m1 false).length = (List.replicate m2 false).length :=
    congrArg List.length hrest2
  simp only [List.length_replicate] at hlen
  exact ⟨hx, hy, hlen⟩

noncomputable def L_pad (S : Rel) : Language :=
  fun w => propBool (∃ x y m, w = padEnc x y m ∧ ∃ z, z.length ≤ m ∧ S x (y ++ z) = true)

def splitEncBits : List Bool → Option (List Bool × List Bool)
  | true :: b :: r => (splitEncBits r).map (fun p => (b :: p.1, p.2))
  | false :: false :: r => some ([], r)
  | _ => none

theorem splitEncBits_sound : ∀ (w bs suf : List Bool),
    splitEncBits w = some (bs, suf) → w = encBits bs ++ [false, false] ++ suf
  | [], _, _, h => by simp [splitEncBits] at h
  | [true], _, _, h => by simp [splitEncBits] at h
  | [false], _, _, h => by simp [splitEncBits] at h
  | false :: true :: _, _, _, h => by simp [splitEncBits] at h
  | false :: false :: r, bs, suf, h => by
      simp only [splitEncBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [encBits]
  | true :: b :: r, bs, suf, h => by
      simp only [splitEncBits, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨bs', suf'⟩, hrec, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have ih := splitEncBits_sound r bs' suf' hrec
      simp [encBits, ih]

theorem splitEncBits_complete (bs suf : List Bool) :
    splitEncBits (encBits bs ++ [false, false] ++ suf) = some (bs, suf) := by
  induction bs with
  | nil => simp [encBits, splitEncBits]
  | cons b r ih =>
      simp only [encBits, List.cons_append, splitEncBits]
      rw [ih]
      rfl

-- ── 3C. 前置解碼驗證程式 `verPreProg` ─────────────────────────────────

private def vT (q q' : Nat) (a b d : Option Sym) (mx my : Bool) (mw : Move) (wd : Option Sym) : Trans :=
  { q := q, a := a, b := b, d := d, q' := q', mx := mx, my := my, mw := mw, wd := wd }

private theorem vT_q (q q' a b d mx my mw wd) : (vT q q' a b d mx my mw wd).q = q := rfl

private def roTape (xl : List Sym) (rem : List Bool) : Tape :=
  { left := xl
    cur := match rem with | [] => none | b :: _ => some b
    right := rem.tail.map some }

private theorem ofStr_eq_roTape (bs : List Bool) : ofStr bs = roTape [] bs := by
  cases bs <;> rfl

@[simp] private theorem rightMove_roTape (xl : List Sym) (b : Bool) (r : List Bool) :
    rightMove (roTape xl (b :: r)) = roTape (some b :: xl) r := by
  cases r <;> rfl

@[simp] private theorem rightMove_roTape_struct (xl : List Sym) (b : Bool) (r : List Bool) :
    { left := (roTape xl (b :: r)).cur :: (roTape xl (b :: r)).left,
      cur := hd (roTape xl (b :: r)).right,
      right := (roTape xl (b :: r)).right.tail } = roTape (some b :: xl) r := by
  cases r <;> rfl

/-- 前置驗證器（佔狀態 `{0} ∪ [3, 20)`，避開 `1` 接受、`2` 拒絕，出口 `baseSim`） -/
def verPreProg (baseSim : Nat) : Program :=
  [ vT 0 3 none none none false false Move.R (some none),
    -- 狀態 3..5：讀 encBits x
    vT 3 4 (some (some true)) none none true false Move.R (some (some true)),
    vT 3 5 (some (some false)) none none true false Move.N none,
    vT 3 2 (some none) none none false false Move.N none,
    vT 4 3 (some (some false)) none none true false Move.R (some (some false)),
    vT 4 3 (some (some true)) none none true false Move.R (some (some true)),
    vT 4 2 (some none) none none false false Move.N none,
    vT 5 6 (some (some false)) none none true false Move.R (some none),
    vT 5 2 none none none false false Move.N none,
    -- 狀態 6..8：讀 encBits y（結束時不寫 none）
    vT 6 7 (some (some true)) none none true false Move.R (some (some true)),
    vT 6 8 (some (some false)) none none true false Move.N none,
    vT 6 2 (some none) none none false false Move.N none,
    vT 7 6 (some (some false)) none none true false Move.R (some (some false)),
    vT 7 6 (some (some true)) none none true false Move.R (some (some true)),
    vT 7 2 (some none) none none false false Move.N none,
    vT 8 9 (some (some false)) none none true false Move.N none,
    vT 8 2 none none none false false Move.N none,
    -- 狀態 9..11：驗證 padding 並附加 z
    vT 9 2 (some (some true)) none none false false Move.N none,
    vT 9 10 (some (some false)) (some (some false)) none true true Move.R (some (some true)),
    vT 9 11 (some (some false)) (some (some true)) none true true Move.R (some (some true)),
    vT 9 9 (some (some false)) (some none) none true false Move.N none,
    vT 9 2 (some none) (some (some false)) none false false Move.N none,
    vT 9 2 (some none) (some (some true)) none false false Move.N none,
    vT 9 15 (some none) (some none) none false false Move.R (some none),
    vT 10 9 none none none false false Move.R (some (some false)),
    vT 11 9 none none none false false Move.R (some (some true)),
    -- 狀態 15..18：補完 none :: 與 encWR none []
    vT 15 16 none none none false false Move.R (some none),
    vT 16 17 none none none false false Move.R (some (some false)),
    vT 17 18 none none none false false Move.L (some (some false)),
    vT 18 baseSim none none none false false Move.L none ]

theorem verPreProg_q_range (baseSim : Nat) :
    ∀ t ∈ verPreProg baseSim, t.q < 20 ∧ t.q ≠ 1 ∧ t.q ≠ 2 := by
  intro t ht
  simp only [verPreProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [vT]; try omega)

private theorem vcfg_step {p : Program} {lo hi : Nat} {c c' : Config} {tr : Trans}
    (hq1 : lo ≤ c.q) (hq2 : c.q < hi)
    (hfm : firstMatch p c = some tr) (happly : applyTrans tr c = c') :
    RunsIn p lo hi 1 c c' :=
  RunsIn.step hq1 hq2 hfm happly (RunsIn.zero c')

local macro "ver_skip_ne" : tactic =>
  `(tactic| repeat (rw [fm_ne]; rotate_left; { simp only [vT_q, wcfg_q]; omega }))

private theorem encRO_zero_append (a b : List Bool) :
    encRO 0 (a ++ b) = encRO 0 a ++ encRO 0 b := by
  simp [encRO, repS_zero, List.flatMap_append]

private theorem encRO_zero_snoc_rev (a : List Bool) (b : Bool) :
    (encRO 0 (a ++ [b])).reverse = some b :: some true :: (encRO 0 a).reverse := by
  rw [encRO_zero_append]
  simp [encRO, repS_zero, List.flatMap_cons]

private theorem verPre_scanX_aux (baseSim : Nat) :
    ∀ (n : Nat) (w : List Bool), w.length ≤ n →
      ∀ (xl : List Sym) (yt : Tape) (acc : List Bool) (W0 wr0 : List Sym), blL wr0 →
      (∀ xs suf, splitEncBits w = some (xs, suf) →
        ∃ steps xl' wr', blL wr' ∧ steps ≤ w.length + 2 ∧
          RunsIn (verPreProg baseSim) 0 20 steps
            (wcfg 3 (roTape xl w) yt ((encRO 0 acc).reverse ++ W0) none wr0)
            (wcfg 6 (roTape xl' suf) yt (none :: (encRO 0 (acc ++ xs)).reverse ++ W0) none wr')) ∧
      (splitEncBits w = none →
        ∃ steps c_err, c_err.q = 2 ∧ steps ≤ w.length + 2 ∧
          RunsIn (verPreProg baseSim) 0 20 steps
            (wcfg 3 (roTape xl w) yt ((encRO 0 acc).reverse ++ W0) none wr0) c_err) := by
  intro n
  induction n with
  | zero =>
      intro w hw xl yt acc W0 wr0 hwr0
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      constructor
      · intro xs suf hs; simp [splitEncBits] at hs
      · intro _
        have hstep : RunsIn (verPreProg baseSim) 0 20 1
            (wcfg 3 (roTape xl []) yt ((encRO 0 acc).reverse ++ W0) none wr0)
            (wcfg 2 (roTape xl []) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
            (by unfold verPreProg; ver_skip_ne
                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
            (by simp [applyTrans, vT, wcfg, moveTape])
        exact ⟨1, _, rfl, by omega, hstep⟩
  | succ n ih =>
      intro w hw xl yt acc W0 wr0 hwr0
      cases w with
      | nil =>
          have := ih [] (by simp) xl yt acc W0 wr0 hwr0
          exact this
      | cons b1 r1 =>
          cases b1 with
          | false =>
              cases r1 with
              | nil =>
                  constructor
                  · intro xs suf hs; simp [splitEncBits] at hs
                  · intro _
                    have h1 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 3 (roTape xl [false]) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                        (wcfg 5 (roTape (some false :: xl) []) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                    have h2 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 5 (roTape (some false :: xl) []) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                        (wcfg 2 (roTape (some false :: xl) []) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape])
                    exact ⟨2, _, rfl, by simp, RunsIn.trans h1 h2⟩
              | cons b2 r2 =>
                  cases b2 with
                  | true =>
                      constructor
                      · intro xs suf hs; simp [splitEncBits] at hs
                      · intro _
                        have h1 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 3 (roTape xl (false :: true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 5 (roTape (some false :: xl) (true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                        have h2 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 5 (roTape (some false :: xl) (true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 2 (roTape (some false :: xl) (true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape])
                        exact ⟨2, _, rfl, by simp, RunsIn.trans h1 h2⟩
                  | false =>
                      constructor
                      · intro xs suf hs
                        simp only [splitEncBits, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        have h1 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 3 (roTape xl (false :: false :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 5 (roTape (some false :: xl) (false :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                        have h2 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 5 (roTape (some false :: xl) (false :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 6 (roTape (some false :: some false :: xl) r2) yt (none :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                        refine ⟨2, some false :: some false :: xl, wr0.tail, blL_tail hwr0, by simp, ?_⟩
                        simpa using RunsIn.trans h1 h2
                      · intro hs; simp [splitEncBits] at hs
          | true =>
              cases r1 with
              | nil =>
                  constructor
                  · intro xs suf hs; simp [splitEncBits] at hs
                  · intro _
                    have h1 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 3 (roTape xl [true]) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                        (wcfg 4 (roTape (some true :: xl) []) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                    have h2 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 4 (roTape (some true :: xl) []) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                        (wcfg 2 (roTape (some true :: xl) []) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape])
                    exact ⟨2, _, rfl, by simp, RunsIn.trans h1 h2⟩
              | cons b2 r2 =>
                  have h1 : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 3 (roTape xl (true :: b2 :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                      (wcfg 4 (roTape (some true :: xl) (b2 :: r2)) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                    vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                      (by unfold verPreProg; ver_skip_ne
                          rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                      (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                  have h2 : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 4 (roTape (some true :: xl) (b2 :: r2)) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                      (wcfg 3 (roTape (some b2 :: some true :: xl) r2) yt
                        ((encRO 0 (acc ++ [b2])).reverse ++ W0) none wr0.tail.tail) := by
                    cases b2
                    · exact vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape,
                              blL_hd (blL_tail hwr0), encRO_zero_snoc_rev])
                    · exact vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape,
                              blL_hd (blL_tail hwr0), encRO_zero_snoc_rev])
                  have hrec := ih r2 (by simp at hw; omega) (some b2 :: some true :: xl) yt (acc ++ [b2]) W0
                    wr0.tail.tail (blL_tail (blL_tail hwr0))
                  constructor
                  · intro xs suf hs
                    simp only [splitEncBits, Option.map_eq_some_iff] at hs
                    rcases hs with ⟨⟨xs', suf'⟩, hxs', heq⟩
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    obtain ⟨st, xl', wr', hwr'_bl, hle, hrun⟩ := hrec.1 xs' suf' hxs'
                    refine ⟨1 + 1 + st, xl', wr', hwr'_bl, by simp; omega, RunsIn.trans (RunsIn.trans h1 h2) ?_⟩
                    simpa [List.append_assoc] using hrun
                  · intro hs
                    have hs' : splitEncBits r2 = none := by
                      simp only [splitEncBits, Option.map_eq_none_iff] at hs
                      exact hs
                    obtain ⟨st, c_err, hq2, hle, hrun⟩ := hrec.2 hs'
                    exact ⟨1 + 1 + st, c_err, hq2, by simp; omega, RunsIn.trans (RunsIn.trans h1 h2) hrun⟩

private theorem verPre_scanY_aux (baseSim : Nat) :
    ∀ (n : Nat) (w : List Bool), w.length ≤ n →
      ∀ (xl : List Sym) (yt : Tape) (acc : List Bool) (W0 wr0 : List Sym), blL wr0 →
      (∀ ys suf, splitEncBits w = some (ys, suf) →
        ∃ steps xl' wr', blL wr' ∧ steps ≤ w.length + 2 ∧
          RunsIn (verPreProg baseSim) 0 20 steps
            (wcfg 6 (roTape xl w) yt ((encRO 0 acc).reverse ++ W0) none wr0)
            (wcfg 9 (roTape xl' suf) yt ((encRO 0 (acc ++ ys)).reverse ++ W0) none wr')) ∧
      (splitEncBits w = none →
        ∃ steps c_err, c_err.q = 2 ∧ steps ≤ w.length + 2 ∧
          RunsIn (verPreProg baseSim) 0 20 steps
            (wcfg 6 (roTape xl w) yt ((encRO 0 acc).reverse ++ W0) none wr0) c_err) := by
  intro n
  induction n with
  | zero =>
      intro w hw xl yt acc W0 wr0 hwr0
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      constructor
      · intro ys suf hs; simp [splitEncBits] at hs
      · intro _
        have hstep : RunsIn (verPreProg baseSim) 0 20 1
            (wcfg 6 (roTape xl []) yt ((encRO 0 acc).reverse ++ W0) none wr0)
            (wcfg 2 (roTape xl []) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
            (by unfold verPreProg; ver_skip_ne
                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
            (by simp [applyTrans, vT, wcfg, moveTape])
        exact ⟨1, _, rfl, by omega, hstep⟩
  | succ n ih =>
      intro w hw xl yt acc W0 wr0 hwr0
      cases w with
      | nil => exact ih [] (by simp) xl yt acc W0 wr0 hwr0
      | cons b1 r1 =>
          cases b1 with
          | false =>
              cases r1 with
              | nil =>
                  constructor
                  · intro ys suf hs; simp [splitEncBits] at hs
                  · intro _
                    have h1 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 6 (roTape xl [false]) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                        (wcfg 8 (roTape (some false :: xl) []) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                    have h2 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 8 (roTape (some false :: xl) []) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                        (wcfg 2 (roTape (some false :: xl) []) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape])
                    exact ⟨2, _, rfl, by simp, RunsIn.trans h1 h2⟩
              | cons b2 r2 =>
                  cases b2 with
                  | true =>
                      constructor
                      · intro ys suf hs; simp [splitEncBits] at hs
                      · intro _
                        have h1 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 6 (roTape xl (false :: true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 8 (roTape (some false :: xl) (true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                        have h2 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 8 (roTape (some false :: xl) (true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 2 (roTape (some false :: xl) (true :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape])
                        exact ⟨2, _, rfl, by simp, RunsIn.trans h1 h2⟩
                  | false =>
                      constructor
                      · intro ys suf hs
                        simp only [splitEncBits, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        have h1 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 6 (roTape xl (false :: false :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 8 (roTape (some false :: xl) (false :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                        have h2 : RunsIn (verPreProg baseSim) 0 20 1
                            (wcfg 8 (roTape (some false :: xl) (false :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                            (wcfg 9 (roTape (some false :: some false :: xl) r2) yt ((encRO 0 (acc ++ [])).reverse ++ W0) none wr0) :=
                          vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                            (by unfold verPreProg; ver_skip_ne
                                rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                            (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
                        exact ⟨2, _, wr0, hwr0, by simp, RunsIn.trans h1 h2⟩
                      · intro hs; simp [splitEncBits] at hs
          | true =>
              cases r1 with
              | nil =>
                  constructor
                  · intro ys suf hs; simp [splitEncBits] at hs
                  · intro _
                    have h1 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 6 (roTape xl [true]) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                        (wcfg 7 (roTape (some true :: xl) []) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                    have h2 : RunsIn (verPreProg baseSim) 0 20 1
                        (wcfg 7 (roTape (some true :: xl) []) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                        (wcfg 2 (roTape (some true :: xl) []) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                      vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape])
                    exact ⟨2, _, rfl, by simp, RunsIn.trans h1 h2⟩
              | cons b2 r2 =>
                  have h1 : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 6 (roTape xl (true :: b2 :: r2)) yt ((encRO 0 acc).reverse ++ W0) none wr0)
                      (wcfg 7 (roTape (some true :: xl) (b2 :: r2)) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                    vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                      (by unfold verPreProg; ver_skip_ne
                          rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                      (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                  have h2 : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 7 (roTape (some true :: xl) (b2 :: r2)) yt (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                      (wcfg 6 (roTape (some b2 :: some true :: xl) r2) yt
                        ((encRO 0 (acc ++ [b2])).reverse ++ W0) none wr0.tail.tail) := by
                    cases b2
                    · exact vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape,
                              blL_hd (blL_tail hwr0), encRO_zero_snoc_rev])
                    · exact vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                        (by unfold verPreProg; ver_skip_ne
                            rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                            rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                        (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape,
                              blL_hd (blL_tail hwr0), encRO_zero_snoc_rev])
                  have hrec := ih r2 (by simp at hw; omega) (some b2 :: some true :: xl) yt (acc ++ [b2]) W0
                    wr0.tail.tail (blL_tail (blL_tail hwr0))
                  constructor
                  · intro ys suf hs
                    simp only [splitEncBits, Option.map_eq_some_iff] at hs
                    rcases hs with ⟨⟨ys', suf'⟩, hys', heq⟩
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    obtain ⟨st, xl', wr', hwr'_bl, hle, hrun⟩ := hrec.1 ys' suf' hys'
                    refine ⟨1 + 1 + st, xl', wr', hwr'_bl, by simp; omega, RunsIn.trans (RunsIn.trans h1 h2) ?_⟩
                    simpa [List.append_assoc] using hrun
                  · intro hs
                    have hs' : splitEncBits r2 = none := by
                      simp only [splitEncBits, Option.map_eq_none_iff] at hs
                      exact hs
                    obtain ⟨st, c_err, hq2, hle, hrun⟩ := hrec.2 hs'
                    exact ⟨1 + 1 + st, c_err, hq2, by simp; omega, RunsIn.trans (RunsIn.trans h1 h2) hrun⟩

private def validPadRem (w z : List Bool) : Prop :=
  (∀ b ∈ w, b = false) ∧ z.length ≤ w.length

private theorem validPadRem_replicate {m : Nat} {z : List Bool} (hz : z.length ≤ m) :
    validPadRem (List.replicate m false) z :=
  ⟨fun b hb => by simp only [List.mem_replicate] at hb; exact hb.2, by simp [hz]⟩

private theorem not_validPadRem_elim {w z : List Bool} (h : ¬ validPadRem w z) :
    (¬ ∀ b ∈ w, b = false) ∨ w.length < z.length := by
  unfold validPadRem at h
  by_cases ha : ∀ b ∈ w, b = false
  · right
    rcases Nat.lt_or_ge w.length z.length with hlt | hle
    · exact hlt
    · exact False.elim (h ⟨ha, hle⟩)
  · exact Or.inl ha

private theorem verPre_padZ_aux (baseSim : Nat) :
    ∀ (w z acc : List Bool) (xl yl : List Sym) (W0 wr0 : List Sym), blL wr0 →
      (validPadRem w z →
        ∃ steps xt' yt' wr', blL wr' ∧ steps ≤ w.length + 2 * z.length + 5 ∧
          RunsIn (verPreProg baseSim) 0 20 steps
            (wcfg 9 (roTape xl w) (roTape yl z) ((encRO 0 acc).reverse ++ W0) none wr0)
            (wcfg baseSim xt' yt' (none :: (encRO 0 (acc ++ z)).reverse ++ W0) none (encWR none [] ++ wr'))) ∧
      (¬ validPadRem w z →
        ∃ steps c_err, c_err.q = 2 ∧ steps ≤ w.length + 2 * z.length + 5 ∧
          RunsIn (verPreProg baseSim) 0 20 steps
            (wcfg 9 (roTape xl w) (roTape yl z) ((encRO 0 acc).reverse ++ W0) none wr0) c_err) := by
  intro w
  induction w with
  | nil =>
      intro z acc xl yl W0 wr0 hwr0
      cases z with
      | nil =>
          constructor
          · intro _
            have h9 : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 9 (roTape xl []) (roTape yl []) ((encRO 0 acc).reverse ++ W0) none wr0)
                (wcfg 15 (roTape xl []) (roTape yl []) (none :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
              vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                (by unfold verPreProg; ver_skip_ne
                    rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                    rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                    rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                    rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                    rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                    rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                    rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd hwr0])
            have h15 : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 15 (roTape xl []) (roTape yl []) (none :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                (wcfg 16 (roTape xl []) (roTape yl []) (none :: none :: (encRO 0 acc).reverse ++ W0) none wr0.tail.tail) :=
              vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                (by unfold verPreProg; ver_skip_ne; rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg])])
                (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr0)])
            have h16 : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 16 (roTape xl []) (roTape yl []) (none :: none :: (encRO 0 acc).reverse ++ W0) none wr0.tail.tail)
                (wcfg 17 (roTape xl []) (roTape yl []) (some false :: none :: none :: (encRO 0 acc).reverse ++ W0) none wr0.tail.tail.tail) :=
              vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                (by unfold verPreProg; ver_skip_ne; rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg])])
                (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail (blL_tail hwr0))])
            have h17 : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 17 (roTape xl []) (roTape yl []) (some false :: none :: none :: (encRO 0 acc).reverse ++ W0) none wr0.tail.tail.tail)
                (wcfg 18 (roTape xl []) (roTape yl []) (none :: none :: (encRO 0 acc).reverse ++ W0) (some false) (some false :: wr0.tail.tail.tail)) :=
              vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                (by unfold verPreProg; ver_skip_ne; rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg])])
                (by simp [applyTrans, vT, wcfg, moveTape, leftMove, writeCell, hd])
            have h18 : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 18 (roTape xl []) (roTape yl []) (none :: none :: (encRO 0 acc).reverse ++ W0) (some false) (some false :: wr0.tail.tail.tail))
                (wcfg baseSim (roTape xl []) (roTape yl []) (none :: (encRO 0 (acc ++ [])).reverse ++ W0) none (encWR none [] ++ wr0.tail.tail.tail)) :=
              vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                (by unfold verPreProg; ver_skip_ne; rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg])])
                (by simp [applyTrans, vT, wcfg, moveTape, leftMove, encWR, encSym, hd])
            exact ⟨5, _, _, wr0.tail.tail.tail, blL_tail (blL_tail (blL_tail hwr0)), by simp,
              RunsIn.trans h9 (RunsIn.trans h15 (RunsIn.trans h16 (RunsIn.trans h17 h18)))⟩
          · intro hbad; exfalso; exact hbad ⟨fun _ h => by simp at h, by simp⟩
      | cons bz rz =>
          constructor
          · intro hv; simp [validPadRem] at hv
          · intro _
            have hstep : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 9 (roTape xl []) (roTape yl (bz :: rz)) ((encRO 0 acc).reverse ++ W0) none wr0)
                (wcfg 2 (roTape xl []) (roTape yl (bz :: rz)) ((encRO 0 acc).reverse ++ W0) none wr0) := by
              cases bz
              · exact vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                  (by unfold verPreProg; ver_skip_ne
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                  (by simp [applyTrans, vT, wcfg, moveTape])
              · exact vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                  (by unfold verPreProg; ver_skip_ne
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                  (by simp [applyTrans, vT, wcfg, moveTape])
            exact ⟨1, _, rfl, by simp, hstep⟩
  | cons bw rw ih =>
      intro z acc xl yl W0 wr0 hwr0
      cases bw with
      | true =>
          constructor
          · intro hv; simp [validPadRem] at hv
          · intro _
            have hstep : RunsIn (verPreProg baseSim) 0 20 1
                (wcfg 9 (roTape xl (true :: rw)) (roTape yl z) ((encRO 0 acc).reverse ++ W0) none wr0)
                (wcfg 2 (roTape xl (true :: rw)) (roTape yl z) ((encRO 0 acc).reverse ++ W0) none wr0) :=
              vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                (by unfold verPreProg; ver_skip_ne
                    rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                (by simp [applyTrans, vT, wcfg, moveTape])
            exact ⟨1, _, rfl, by simp, hstep⟩
      | false =>
          cases z with
          | nil =>
              have h1 : RunsIn (verPreProg baseSim) 0 20 1
                  (wcfg 9 (roTape xl (false :: rw)) (roTape yl []) ((encRO 0 acc).reverse ++ W0) none wr0)
                  (wcfg 9 (roTape (some false :: xl) rw) (roTape yl []) ((encRO 0 acc).reverse ++ W0) none wr0) :=
                vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                  (by unfold verPreProg; ver_skip_ne
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                      rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                  (by simp [applyTrans, vT, wcfg, moveTape, rightMove_roTape])
              have hrec := ih [] acc (some false :: xl) yl W0 wr0 hwr0
              constructor
              · intro hv
                have hv' : validPadRem rw [] := ⟨fun b hb => hv.1 b (by simp [hb]), by simp⟩
                obtain ⟨st, xt', yt', wr', hwr'_bl, hle, hrun⟩ := hrec.1 hv'
                exact ⟨1 + st, xt', yt', wr', hwr'_bl, by simp only [List.length_nil, List.length_cons] at hle ⊢; omega, RunsIn.trans h1 hrun⟩
              · intro hbad
                have hbad' : ¬ validPadRem rw [] := fun hv' =>
                  hbad ⟨fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb
                    · rfl
                    · exact hv'.1 b hb,
                    by simp⟩
                obtain ⟨st, c_err, hq2, hle, hrun⟩ := hrec.2 hbad'
                exact ⟨1 + st, c_err, hq2, by simp only [List.length_nil, List.length_cons] at hle ⊢; omega, RunsIn.trans h1 hrun⟩
          | cons bz rz =>
              have hstep2 : RunsIn (verPreProg baseSim) 0 20 2
                  (wcfg 9 (roTape xl (false :: rw)) (roTape yl (bz :: rz)) ((encRO 0 acc).reverse ++ W0) none wr0)
                  (wcfg 9 (roTape (some false :: xl) rw) (roTape (some bz :: yl) rz)
                    ((encRO 0 (acc ++ [bz])).reverse ++ W0) none wr0.tail.tail) := by
                cases bz
                · have ha : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 9 (roTape xl (false :: rw)) (roTape yl (false :: rz)) ((encRO 0 acc).reverse ++ W0) none wr0)
                      (wcfg 10 (roTape (some false :: xl) rw) (roTape (some false :: yl) rz)
                        (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                    vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                      (by unfold verPreProg; ver_skip_ne
                          rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                          rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                      (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                  have hb : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 10 (roTape (some false :: xl) rw) (roTape (some false :: yl) rz)
                        (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                      (wcfg 9 (roTape (some false :: xl) rw) (roTape (some false :: yl) rz)
                        ((encRO 0 (acc ++ [false])).reverse ++ W0) none wr0.tail.tail) :=
                    vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                      (by unfold verPreProg; ver_skip_ne; rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg])])
                      (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr0), encRO_zero_snoc_rev])
                  exact RunsIn.trans ha hb
                · have ha : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 9 (roTape xl (false :: rw)) (roTape yl (true :: rz)) ((encRO 0 acc).reverse ++ W0) none wr0)
                      (wcfg 11 (roTape (some false :: xl) rw) (roTape (some true :: yl) rz)
                        (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail) :=
                    vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                      (by unfold verPreProg; ver_skip_ne
                          rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                          rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                          rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
                      (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, rightMove_roTape, blL_hd hwr0])
                  have hb : RunsIn (verPreProg baseSim) 0 20 1
                      (wcfg 11 (roTape (some false :: xl) rw) (roTape (some true :: yl) rz)
                        (some true :: (encRO 0 acc).reverse ++ W0) none wr0.tail)
                      (wcfg 9 (roTape (some false :: xl) rw) (roTape (some true :: yl) rz)
                        ((encRO 0 (acc ++ [true])).reverse ++ W0) none wr0.tail.tail) :=
                    vcfg_step (by simp [wcfg, initConfig]) (by simp [wcfg, initConfig])
                      (by unfold verPreProg; ver_skip_ne; rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg])])
                      (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr0), encRO_zero_snoc_rev])
                  exact RunsIn.trans ha hb
              have hrec := ih rz (acc ++ [bz]) (some false :: xl) (some bz :: yl) W0 wr0.tail.tail (blL_tail (blL_tail hwr0))
              constructor
              · intro hv
                have hv' : validPadRem rw rz :=
                  ⟨fun b hb => hv.1 b (by simp [hb]), by have := hv.2; simp at this; omega⟩
                obtain ⟨st, xt', yt', wr', hwr'_bl, hle, hrun⟩ := hrec.1 hv'
                refine ⟨2 + st, xt', yt', wr', hwr'_bl, by simp; omega, RunsIn.trans hstep2 ?_⟩
                simpa [List.append_assoc] using hrun
              · intro hbad
                have hbad' : ¬ validPadRem rw rz := fun hv' =>
                  hbad ⟨fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb
                    · rfl
                    · exact hv'.1 b hb,
                    by have := hv'.2; simp; omega⟩
                obtain ⟨st, c_err, hq2, hle, hrun⟩ := hrec.2 hbad'
                exact ⟨2 + st, c_err, hq2, by simp; omega, RunsIn.trans hstep2 hrun⟩

private theorem verPreProg_run_summary (baseSim : Nat) (w z : List Bool) :
    (∀ x y m, w = padEnc x y m → z.length ≤ m →
      ∃ steps xt' yt' wr', blL wr' ∧ steps ≤ 4 * w.length + 4 * z.length + 12 ∧
        RunsIn (verPreProg baseSim) 0 20 steps (initConfig w z)
          (wcfg baseSim xt' yt' (simTapeWL [] 0 0 x (y ++ z) (ofStr [])) none (encWR (ofStr [] : Tape).cur (ofStr [] : Tape).right ++ wr'))) ∧
    ((¬ ∃ x y m, w = padEnc x y m ∧ z.length ≤ m) →
      ∃ steps c_err, c_err.q = 2 ∧ steps ≤ 4 * w.length + 4 * z.length + 12 ∧
        RunsIn (verPreProg baseSim) 0 20 steps (initConfig w z) c_err) := by
  have hboot : RunsIn (verPreProg baseSim) 0 20 1
      (initConfig w z) (wcfg 3 (roTape [] w) (roTape [] z) ((encRO 0 []).reverse ++ [none]) none []) := by
    refine vcfg_step (tr := vT 0 3 none none none false false Move.R (some none))
      (by simp [initConfig]) (by simp [initConfig]) ?_ ?_
    · show firstMatch (verPreProg baseSim) (initConfig w z) = some (vT 0 3 none none none false false Move.R (some none))
      unfold verPreProg
      exact firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, initConfig])
    · rw [initConfig, ofStr_eq_roTape w, ofStr_eq_roTape z]
      simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, encRO, repS_zero, ofStr, hd]
  have hx := verPre_scanX_aux baseSim w.length w (Nat.le_refl _) [] (roTape [] z) [] [none] [] blL_nil
  constructor
  · intro x y m hw hz
    have hw_split : splitEncBits w = some (x, encBits y ++ [false, false] ++ List.replicate m false) := by
      have hsc := splitEncBits_complete x (encBits y ++ [false, false] ++ List.replicate m false)
      simpa [padEnc, hw, List.append_assoc] using hsc
    obtain ⟨stX, xl1, wr1, hwr1_bl, hleX, hrunX⟩ := hx.1 _ _ hw_split
    have hy := verPre_scanY_aux baseSim (encBits y ++ [false, false] ++ List.replicate m false).length
      (encBits y ++ [false, false] ++ List.replicate m false) (Nat.le_refl _)
      xl1 (roTape [] z) [] (none :: (encRO 0 ([] ++ x)).reverse ++ [none]) wr1 hwr1_bl
    have hy_split : splitEncBits (encBits y ++ [false, false] ++ List.replicate m false) =
        some (y, List.replicate m false) := splitEncBits_complete y _
    obtain ⟨stY, xl2, wr2, hwr2_bl, hleY, hrunY⟩ := hy.1 _ _ hy_split
    have hz_all := verPre_padZ_aux baseSim (List.replicate m false) z ([] ++ y) xl2 []
      (none :: (encRO 0 ([] ++ x)).reverse ++ [none]) wr2 hwr2_bl
    obtain ⟨stZ, xt', yt', wr', hwr'_bl, hleZ, hrunZ⟩ := hz_all.1 (validPadRem_replicate hz)
    have h1 := RunsIn.trans hboot (RunsIn.trans hrunX (RunsIn.trans hrunY hrunZ))
    have hwlen : (encBits y ++ [false, false] ++ List.replicate m false).length ≤ w.length := by
      rw [hw, padEnc_len]; simp [encBits_len, List.length_replicate]; omega
    have hmlen : m ≤ w.length := by rw [hw, padEnc_len]; omega
    refine ⟨1 + (stX + (stY + stZ)), xt', yt', wr', hwr'_bl, ?_, ?_⟩
    · simp only [List.length_replicate] at hleZ; omega
    · simpa [simTapeWL, encWL, ofStr, List.append_assoc] using h1
  · intro hnot
    cases hxs : splitEncBits w with
    | none =>
        obtain ⟨stX, c_err, hq2, hleX, hrunX⟩ := hx.2 hxs
        exact ⟨_, c_err, hq2, by omega, RunsIn.trans hboot hrunX⟩
    | some pX =>
        rcases pX with ⟨x, suf1⟩
        obtain ⟨stX, xl1, wr1, hwr1_bl, hleX, hrunX⟩ := hx.1 x suf1 hxs
        have hw_x := splitEncBits_sound w x suf1 hxs
        have hsuf1_len : suf1.length ≤ w.length := by
          rw [hw_x]; simp [encBits_len]; omega
        have hy := verPre_scanY_aux baseSim suf1.length suf1 (Nat.le_refl _)
          xl1 (roTape [] z) [] (none :: (encRO 0 ([] ++ x)).reverse ++ [none]) wr1 hwr1_bl
        cases hys : splitEncBits suf1 with
        | none =>
            obtain ⟨stY, c_err, hq2, hleY, hrunY⟩ := hy.2 hys
            exact ⟨_, c_err, hq2, by omega,
              RunsIn.trans hboot (RunsIn.trans hrunX hrunY)⟩
        | some pY =>
            rcases pY with ⟨y, suf2⟩
            obtain ⟨stY, xl2, wr2, hwr2_bl, hleY, hrunY⟩ := hy.1 y suf2 hys
            have hsuf1_y := splitEncBits_sound suf1 y suf2 hys
            have hsuf2_len : suf2.length ≤ w.length := by
              rw [hsuf1_y] at hsuf1_len; simp [encBits_len] at hsuf1_len; omega
            have hz_all := verPre_padZ_aux baseSim suf2 z ([] ++ y) xl2 []
              (none :: (encRO 0 ([] ++ x)).reverse ++ [none]) wr2 hwr2_bl
            have hnot_pad : ¬ validPadRem suf2 z := by
              intro hval
              apply hnot
              have hrep : suf2 = List.replicate suf2.length false := by
                apply List.eq_replicate_iff.mpr
                exact ⟨rfl, hval.1⟩
              refine ⟨x, y, suf2.length, ?_, hval.2⟩
              unfold padEnc
              rw [hw_x, hsuf1_y, ← hrep]
              simp [List.append_assoc]
            obtain ⟨stZ, c_err, hq2, hleZ, hrunZ⟩ := hz_all.2 hnot_pad
            exact ⟨_, c_err, hq2, by omega,
              RunsIn.trans hboot (RunsIn.trans hrunX (RunsIn.trans hrunY hrunZ))⟩

-- ── 3D. 總裝 `verPadProg` 與 `inNP_L_pad` ─────────────────────────────────

def verPadProg (pS : Program) : Program :=
  verPreProg 20 ++ simWorkProg pS 20 1 2

theorem verPadProg_halt_1_2 (pS : Program) {c : Config} (hq : c.q = 1 ∨ c.q = 2) :
    Halted (verPadProg pS) c := by
  apply firstMatch_none_forall_ne
  intro t ht
  simp only [verPadProg, List.mem_append] at ht
  rcases ht with ht | ht
  · have := verPreProg_q_range 20 t ht
    omega
  · have := simWorkProg_q_range pS 20 1 2 t ht
    omega

theorem inNP_L_pad {S : Rel} (hS : InP2R S) : InNP (L_pad S) := by
  obtain ⟨pS, TS, hTS_poly, hTS_dec⟩ := hS
  obtain ⟨cS, kS, hcS⟩ := hTS_poly
  let TB : Nat → Nat := polyB cS kS
  let Tbound : Nat → Nat := fun n => 4 * n + 12 + simBound (TB n) n
  have hT_poly : Poly Tbound := by
    dsimp only [Tbound]
    exact poly_add (poly_add_const (poly_const_mul 4 poly_id) 12) (poly_simBound (poly_polyB cS kS))
  have hT_ge : ∀ n, n ≤ Tbound n := fun n => by
    dsimp only [Tbound]; omega
  refine ⟨verPadProg pS, Tbound, hT_poly, ?_, ?_⟩
  · intro w z
    by_cases hvalid : ∃ x y m, w = padEnc x y m ∧ z.length ≤ m
    · rcases hvalid with ⟨x, y, m, hw, hz⟩
      obtain ⟨st1, xt1, yt1, wr1, hwr1_bl, hle1, hrun1⟩ :=
        (verPreProg_run_summary 20 w z).1 x y m hw hz
      have hrun1_emb := RunsIn.embed (full := verPadProg pS)
        (p1 := []) (sub := verPreProg 20) (p2 := simWorkProg pS 20 1 2)
        (lo := 0) (hi := 20) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
        (by simp [verPadProg]) (fun _ h => by simp at h) (by omega) (by omega) hrun1
      have htS_halt : Halted pS (run pS (TS (x.length + (y ++ z).length)) (initConfig x (y ++ z))) :=
        (hTS_dec x (y ++ z)).1
      have hxy_le : x.length + (y ++ z).length ≤ w.length + z.length := by
        rw [hw, padEnc_len]; simp; omega
      have hts_le : TS (x.length + (y ++ z).length) ≤ TB (w.length + z.length) :=
        Nat.le_trans (hcS _) (polyB_mono cS kS hxy_le)
      obtain ⟨r_ts, hr_ts⟩ := Nat.exists_eq_add_of_le hts_le
      have hTB_halt : Halted pS (run pS (TB (w.length + z.length)) (initConfig x (y ++ z))) := by
        rw [hr_ts, run_cong_of_halted htS_halt r_ts]; exact htS_halt
      obtain ⟨st2, xD, yD, xR, yR, ws_end, wr2, _, hle2, hrun2⟩ :=
        simWorkProg_run pS 20 1 2 (TB (w.length + z.length)) x (y ++ z) hTB_halt xt1 yt1 [] wr1 hwr1_bl
      have hrun2_emb := RunsIn.embed (full := verPadProg pS)
        (p1 := verPreProg 20) (sub := simWorkProg pS 20 1 2) (p2 := [])
        (lo := 20) (hi := 20 + numStates pS * simSlotW) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
        (by simp [verPadProg])
        (fun t ht => (verPreProg_q_range 20 t ht).1)
        (by omega) (by omega) hrun2
      have htot := RunsIn.trans hrun1_emb (by simpa [stateEntry] using hrun2_emb)
      have hsim_le : simBound (TB (w.length + z.length)) (x.length + (y ++ z).length) ≤
          simBound (TB (w.length + z.length)) (w.length + z.length) :=
        simBound_mono (Nat.le_refl _) hxy_le
      have hsum_le : st1 + st2 ≤ Tbound (w.length + z.length) := by
        dsimp only [Tbound]; omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum_le
      have hhalt_end : Halted (verPadProg pS)
          (run (verPadProg pS) (st1 + st2) (initConfig w z)) := by
        rw [htot.to_run]
        apply verPadProg_halt_1_2
        split <;> simp
      show Halted (verPadProg pS) (run (verPadProg pS) (Tbound (w.length + z.length)) (initConfig w z))
      rw [hr, run_cong_of_halted hhalt_end r]
      exact hhalt_end
    · obtain ⟨st1, c_err, hq2, hle1, hrun1⟩ := (verPreProg_run_summary 20 w z).2 hvalid
      have hrun1_emb := RunsIn.embed (full := verPadProg pS)
        (p1 := []) (sub := verPreProg 20) (p2 := simWorkProg pS 20 1 2)
        (lo := 0) (hi := 20) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
        (by simp [verPadProg]) (fun _ h => by simp at h) (by omega) (by omega) hrun1
      have hsum_le : st1 ≤ Tbound (w.length + z.length) := by dsimp only [Tbound]; omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum_le
      have hhalt_end : Halted (verPadProg pS) (run (verPadProg pS) st1 (initConfig w z)) := by
        rw [hrun1_emb.to_run]
        exact verPadProg_halt_1_2 pS (Or.inr hq2)
      show Halted (verPadProg pS) (run (verPadProg pS) (Tbound (w.length + z.length)) (initConfig w z))
      rw [hr, run_cong_of_halted hhalt_end r]
      exact hhalt_end
  · intro w
    refine Iff.trans propBool_true ⟨?_, ?_⟩
    · rintro ⟨x, y, m, hw, z, hz, hSxy⟩
      refine ⟨z, Nat.le_trans (by rw [hw, padEnc_len]; omega) (hT_ge w.length), ?_⟩
      obtain ⟨st1, xt1, yt1, wr1, hwr1_bl, hle1, hrun1⟩ :=
        (verPreProg_run_summary 20 w z).1 x y m hw hz
      have hrun1_emb := RunsIn.embed (full := verPadProg pS)
        (p1 := []) (sub := verPreProg 20) (p2 := simWorkProg pS 20 1 2)
        (lo := 0) (hi := 20) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
        (by simp [verPadProg]) (fun _ h => by simp at h) (by omega) (by omega) hrun1
      have htS_dec := hTS_dec x (y ++ z)
      have hxy_le : x.length + (y ++ z).length ≤ w.length + z.length := by
        rw [hw, padEnc_len]; simp; omega
      have hts_le : TS (x.length + (y ++ z).length) ≤ TB (w.length + z.length) :=
        Nat.le_trans (hcS _) (polyB_mono cS kS hxy_le)
      obtain ⟨r_ts, hr_ts⟩ := Nat.exists_eq_add_of_le hts_le
      have hTB_halt : Halted pS (run pS (TB (w.length + z.length)) (initConfig x (y ++ z))) := by
        rw [hr_ts, run_cong_of_halted htS_dec.1 r_ts]; exact htS_dec.1
      have hTB_acc : (run pS (TB (w.length + z.length)) (initConfig x (y ++ z))).q == 1 := by
        rw [hr_ts, run_cong_of_halted htS_dec.1 r_ts]
        rw [htS_dec.2, hSxy]
      obtain ⟨st2, xD, yD, xR, yR, ws_end, wr2, _, hle2, hrun2⟩ :=
        simWorkProg_run pS 20 1 2 (TB (w.length + z.length)) x (y ++ z) hTB_halt xt1 yt1 [] wr1 hwr1_bl
      have hrun2_emb := RunsIn.embed (full := verPadProg pS)
        (p1 := verPreProg 20) (sub := simWorkProg pS 20 1 2) (p2 := [])
        (lo := 20) (hi := 20 + numStates pS * simSlotW) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
        (by simp [verPadProg])
        (fun t ht => (verPreProg_q_range 20 t ht).1)
        (by omega) (by omega) hrun2
      have htot := RunsIn.trans hrun1_emb (by simpa [stateEntry] using hrun2_emb)
      have hsim_le : simBound (TB (w.length + z.length)) (x.length + (y ++ z).length) ≤
          simBound (TB (w.length + z.length)) (w.length + z.length) :=
        simBound_mono (Nat.le_refl _) hxy_le
      have hsum_le : st1 + st2 ≤ Tbound (w.length + z.length) := by
        dsimp only [Tbound]; omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum_le
      have hhalt_end : Halted (verPadProg pS)
          (run (verPadProg pS) (st1 + st2) (initConfig w z)) := by
        rw [htot.to_run]
        apply verPadProg_halt_1_2
        split <;> simp
      rw [hr, run_cong_of_halted hhalt_end r, htot.to_run]
      have hTB_eq : (run pS (TB (w.length + z.length)) (initConfig x (y ++ z))).q = 1 :=
        beq_iff_eq.mp hTB_acc
      simp [wcfg, hTB_eq]
    · rintro ⟨z, _, hacc⟩
      by_cases hvalid : ∃ x y m, w = padEnc x y m ∧ z.length ≤ m
      · rcases hvalid with ⟨x, y, m, hw, hz⟩
        refine ⟨x, y, m, hw, z, hz, ?_⟩
        obtain ⟨st1, xt1, yt1, wr1, hwr1_bl, hle1, hrun1⟩ :=
          (verPreProg_run_summary 20 w z).1 x y m hw hz
        have hrun1_emb := RunsIn.embed (full := verPadProg pS)
          (p1 := []) (sub := verPreProg 20) (p2 := simWorkProg pS 20 1 2)
          (lo := 0) (hi := 20) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
          (by simp [verPadProg]) (fun _ h => by simp at h) (by omega) (by omega) hrun1
        have htS_dec := hTS_dec x (y ++ z)
        have hxy_le : x.length + (y ++ z).length ≤ w.length + z.length := by
          rw [hw, padEnc_len]; simp; omega
        have hts_le : TS (x.length + (y ++ z).length) ≤ TB (w.length + z.length) :=
          Nat.le_trans (hcS _) (polyB_mono cS kS hxy_le)
        obtain ⟨r_ts, hr_ts⟩ := Nat.exists_eq_add_of_le hts_le
        have hTB_halt : Halted pS (run pS (TB (w.length + z.length)) (initConfig x (y ++ z))) := by
          rw [hr_ts, run_cong_of_halted htS_dec.1 r_ts]; exact htS_dec.1
        obtain ⟨st2, xD, yD, xR, yR, ws_end, wr2, _, hle2, hrun2⟩ :=
          simWorkProg_run pS 20 1 2 (TB (w.length + z.length)) x (y ++ z) hTB_halt xt1 yt1 [] wr1 hwr1_bl
        have hrun2_emb := RunsIn.embed (full := verPadProg pS)
          (p1 := verPreProg 20) (sub := simWorkProg pS 20 1 2) (p2 := [])
          (lo := 20) (hi := 20 + numStates pS * simSlotW) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
          (by simp [verPadProg])
          (fun t ht => (verPreProg_q_range 20 t ht).1)
          (by omega) (by omega) hrun2
        have htot := RunsIn.trans hrun1_emb (by simpa [stateEntry] using hrun2_emb)
        have hsim_le : simBound (TB (w.length + z.length)) (x.length + (y ++ z).length) ≤
            simBound (TB (w.length + z.length)) (w.length + z.length) :=
          simBound_mono (Nat.le_refl _) hxy_le
        have hsum_le : st1 + st2 ≤ Tbound (w.length + z.length) := by
          dsimp only [Tbound]; omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum_le
        have hhalt_end : Halted (verPadProg pS)
            (run (verPadProg pS) (st1 + st2) (initConfig w z)) := by
          rw [htot.to_run]
          apply verPadProg_halt_1_2
          split <;> simp
        rw [hr, run_cong_of_halted hhalt_end r, htot.to_run] at hacc
        have hq1 : ((run pS (TB (w.length + z.length)) (initConfig x (y ++ z))).q == 1) = true := by
          by_cases hq_eq : (run pS (TB (w.length + z.length)) (initConfig x (y ++ z))).q = 1
          · rw [hq_eq]; rfl
          · simp [wcfg, hq_eq] at hacc
        rw [hr_ts, run_cong_of_halted htS_dec.1 r_ts, htS_dec.2] at hq1
        exact hq1
      · obtain ⟨st1, c_err, hq2, hle1, hrun1⟩ := (verPreProg_run_summary 20 w z).2 hvalid
        have hrun1_emb := RunsIn.embed (full := verPadProg pS)
          (p1 := []) (sub := verPreProg 20) (p2 := simWorkProg pS 20 1 2)
          (lo := 0) (hi := 20) (lo' := 0) (hi' := 20 + numStates pS * simSlotW)
          (by simp [verPadProg]) (fun _ h => by simp at h) (by omega) (by omega) hrun1
        have hsum_le : st1 ≤ Tbound (w.length + z.length) := by dsimp only [Tbound]; omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum_le
        have hhalt_end : Halted (verPadProg pS) (run (verPadProg pS) st1 (initConfig w z)) := by
          rw [hrun1_emb.to_run]
          exact verPadProg_halt_1_2 pS (Or.inr hq2)
        rw [hr, run_cong_of_halted hhalt_end r, hrun1_emb.to_run, hq2] at hacc
        simp at hacc

-- ═══════════════════ 4. `polyBuildProg`、`evalPadProg` 與無介面 PH 坍塌 ═══════════════════

-- ── 4A. 區段堆疊 `blocksWL` / `blocksWR` 與雙向跨區元件 ────────────────────

def blocksWL : List (List Sym) → List Sym
  | [] => []
  | b :: rest => b.reverse ++ none :: blocksWL rest

def blocksWR : List (List Sym) → List Sym
  | [] => []
  | b :: rest => blocksWR rest ++ b ++ [none]

def allNbL (bs : List (List Sym)) : Prop := ∀ b ∈ bs, nbL b

def blocksLen : List (List Sym) → Nat
  | [] => 0
  | b :: rest => b.length + 1 + blocksLen rest

private theorem blocksWL_append (a b : List (List Sym)) :
    blocksWL (a ++ b) = blocksWL a ++ blocksWL b := by
  induction a with
  | nil => rfl
  | cons x r ih => simp [blocksWL, ih, List.append_assoc]

private theorem blocksLen_append (a b : List (List Sym)) :
    blocksLen (a ++ b) = blocksLen a + blocksLen b := by
  induction a with
  | nil => simp [blocksLen]
  | cons x r ih => simp [blocksLen, ih]; omega

private theorem allNbL_nil : allNbL [] := fun _ h => by simp at h

private theorem allNbL_cons {b : List Sym} {rest : List (List Sym)} (hb : nbL b) (hr : allNbL rest) :
    allNbL (b :: rest) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb
  · exact hr x hx

private theorem allNbL_append {a b : List (List Sym)} (ha : allNbL a) (hb : allNbL b) :
    allNbL (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

private theorem scanL_toN_rule {sub : Program} {lo hi s s_exit : Nat}
    (hlo : lo ≤ s) (hhi : s < hi)
    (hF : ∀ x y l r, firstMatch sub (wcfg s x y l (some false) r) =
        some (mT s s (some (some false)) Move.L none))
    (hT : ∀ x y l r, firstMatch sub (wcfg s x y l (some true) r) =
        some (mT s s (some (some true)) Move.L none))
    (hN : ∀ x y l r, firstMatch sub (wcfg s x y l none r) =
        some (mT s s_exit (some none) Move.N none))
    (A : List Sym) (hA : nbL A) (xt yt : Tape) (L wr : List Sym) :
    RunsIn sub lo hi (A.length + 1)
      (wcfg s xt yt (A ++ none :: L).tail (hd (A ++ none :: L)) wr)
      (wcfg s_exit xt yt L none (A.reverse ++ wr)) := by
  have h1 := sub_scanL_eq hlo hhi hT hF A hA xt yt (A ++ none :: L).tail wr
    (hd (A ++ none :: L)) none L (hd_cons_tail_append A none L)
  have h2 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) hlo hhi (hN xt yt L (A.reverse ++ wr))
    (applyT_N (q := s) (q' := s_exit) (d := some none) (c0 := none) (xt := xt) (yt := yt) L (A.reverse ++ wr))
  exact RunsIn.trans h1 h2

private theorem enT_none_ok {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
    enabled (mT q q' (some none) mv wd) (wcfg q xt yt wl none wr) = true := by
  simp [mT, wcfg, enabled, optMatch]

@[elab_as_elim]
private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l a, P l → P (l ++ [a])) : ∀ l, P l := by
  intro l
  suffices ∀ r : List α, P r.reverse by simpa using this l.reverse
  intro r
  induction r with
  | nil => exact hnil
  | cons a r ih => simpa using hsnoc r.reverse a ih

def skip1L (b next : Nat) : Program :=
  [ mT b (b + 1) none Move.L none,
    mT (b + 1) (b + 1) (some (some false)) Move.L none,
    mT (b + 1) (b + 1) (some (some true)) Move.L none,
    mT (b + 1) next (some none) Move.N none ]

theorem skip1L_q_range (b next : Nat) : ∀ t ∈ skip1L b next, b ≤ t.q ∧ t.q < b + 2 := by
  intro t ht
  simp only [skip1L, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

theorem skip1L_run (b next : Nat) (xt yt : Tape) (A : List Sym) (hA : nbL A) (wl0 R : List Sym) :
    RunsIn (skip1L b next) b (b + 2) (A.length + 2)
      (wcfg b xt yt (A.reverse ++ none :: wl0) none R)
      (wcfg next xt yt wl0 none (A ++ none :: R)) := by
  have h0 := RunsIn.singleW (sub := skip1L b next) (lo := b) (hi := b + 2) (by omega) (by omega)
    (by unfold skip1L; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) (A.reverse ++ none :: wl0) R)
  have h1 := scanL_toN_rule (sub := skip1L b next) (lo := b) (hi := b + 2) (s := b + 1) (s_exit := next)
    (by omega) (by omega)
    (fun x y l r => by unfold skip1L; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold skip1L; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold skip1L; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
    A.reverse (nbL_reverse hA) xt yt wl0 (none :: R)
  have htot := RunsIn.trans h0 h1
  have hlen : 1 + (A.reverse.length + 1) = A.length + 2 := by simp; omega
  rw [hlen, List.reverse_reverse] at htot
  exact htot

def skipNonesLProg (b : Nat) : Nat → Program
  | 0 => []
  | d + 1 => skip1L b (b + 2) ++ skipNonesLProg (b + 2) d

theorem skipNonesLProg_q_range (b d : Nat) :
    ∀ t ∈ skipNonesLProg b d, b ≤ t.q ∧ t.q < b + 2 * d := by
  induction d generalizing b with
  | zero => intro t ht; simp [skipNonesLProg] at ht
  | succ d ih =>
      intro t ht
      simp only [skipNonesLProg, List.mem_append] at ht
      rcases ht with ht | ht
      · have := skip1L_q_range b (b + 2) t ht; omega
      · have := ih (b + 2) t ht; omega

theorem skipNonesLProg_run (b : Nat) (front : List (List Sym)) (hfront : allNbL front)
    (xt yt : Tape) (wl0 R : List Sym) :
    ∃ steps, steps ≤ 2 * blocksLen front ∧
      RunsIn (skipNonesLProg b front.length) b (b + 2 * front.length) steps
        (wcfg b xt yt (blocksWL front ++ wl0) none R)
        (wcfg (b + 2 * front.length) xt yt wl0 none (blocksWR front ++ R)) := by
  induction front generalizing b R with
  | nil =>
      refine ⟨0, by simp [blocksLen], ?_⟩
      simpa [blocksWL, blocksWR] using RunsIn.zero (wcfg b xt yt wl0 none R)
  | cons a rest ih =>
      have ha : nbL a := hfront a (by simp)
      have hrest : allNbL rest := fun x hx => hfront x (by simp [hx])
      have h1_raw := skip1L_run b (b + 2) xt yt a ha (blocksWL rest ++ wl0) R
      have h1 := RunsIn.embed (full := skipNonesLProg b (rest.length + 1))
        (p1 := []) (sub := skip1L b (b + 2)) (p2 := skipNonesLProg (b + 2) rest.length)
        (lo := b) (hi := b + 2) (lo' := b) (hi' := b + 2 * (rest.length + 1))
        (by simp [skipNonesLProg]) (fun _ h => by simp at h) (by omega) (by omega) h1_raw
      obtain ⟨st2, hle2, h2_raw⟩ := ih (b + 2) hrest (a ++ none :: R)
      have h2 := RunsIn.embed (full := skipNonesLProg b (rest.length + 1))
        (p1 := skip1L b (b + 2)) (sub := skipNonesLProg (b + 2) rest.length) (p2 := [])
        (lo := b + 2) (hi := b + 2 + 2 * rest.length) (lo' := b) (hi' := b + 2 * (rest.length + 1))
        (by simp [skipNonesLProg])
        (fun u hu => (skip1L_q_range b (b + 2) u hu).2) (by omega) (by omega) h2_raw
      have htot := RunsIn.trans h1 h2
      refine ⟨a.length + 2 + st2, ?_, ?_⟩
      · simp only [blocksLen]; omega
      · exact RunsIn.cast (by simp [blocksWL, List.append_assoc])
          (by simp [blocksWR, List.append_assoc]; congr 1; omega) htot

def skip1R (b next : Nat) : Program :=
  [ mT b (b + 1) none Move.R none,
    mT (b + 1) (b + 1) (some (some false)) Move.R none,
    mT (b + 1) (b + 1) (some (some true)) Move.R none,
    mT (b + 1) next (some none) Move.N none ]

theorem skip1R_q_range (b next : Nat) : ∀ t ∈ skip1R b next, b ≤ t.q ∧ t.q < b + 2 := by
  intro t ht
  simp only [skip1R, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

theorem skip1R_run (b next : Nat) (xt yt : Tape) (A : List Sym) (hA : nbL A) (wl0 R : List Sym) :
    RunsIn (skip1R b next) b (b + 2) (A.length + 2)
      (wcfg b xt yt wl0 none (A ++ none :: R))
      (wcfg next xt yt (A.reverse ++ none :: wl0) none R) := by
  have h0 := RunsIn.singleW (sub := skip1R b next) (lo := b) (hi := b + 2) (by omega) (by omega)
    (by unfold skip1R; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_R (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt) wl0 (A ++ none :: R))
  have h1 := scanR_toN_rule (sub := skip1R b next) (lo := b) (hi := b + 2) (s := b + 1) (s_exit := next)
    (by omega) (by omega)
    (fun x y l r => by unfold skip1R; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
    (fun x y l r => by unfold skip1R; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
    (fun x y l r => by unfold skip1R; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
    A hA xt yt (none :: wl0) R
  have htot := RunsIn.trans h0 h1
  have hlen : 1 + (A.length + 1) = A.length + 2 := by omega
  rw [hlen] at htot
  exact htot

def skipNonesRProg (b : Nat) : Nat → Program
  | 0 => []
  | d + 1 => skipNonesRProg b d ++ skip1R (b + 2 * d) (b + 2 * d + 2)

theorem skipNonesRProg_q_range (b d : Nat) :
    ∀ t ∈ skipNonesRProg b d, b ≤ t.q ∧ t.q < b + 2 * d := by
  induction d with
  | zero => intro t ht; simp [skipNonesRProg] at ht
  | succ d ih =>
      intro t ht
      simp only [skipNonesRProg, List.mem_append] at ht
      rcases ht with ht | ht
      · have := ih t ht; omega
      · have := skip1R_q_range (b + 2 * d) (b + 2 * d + 2) t ht; omega

theorem skipNonesRProg_run (b : Nat) (front : List (List Sym)) (hfront : allNbL front)
    (xt yt : Tape) (wl0 R : List Sym) :
    ∃ steps, steps ≤ 2 * blocksLen front ∧
      RunsIn (skipNonesRProg b front.length) b (b + 2 * front.length) steps
        (wcfg b xt yt wl0 none (blocksWR front ++ R))
        (wcfg (b + 2 * front.length) xt yt (blocksWL front ++ wl0) none R) := by
  induction front generalizing R with
  | nil =>
      refine ⟨0, by simp [blocksLen], ?_⟩
      simpa [blocksWL, blocksWR] using RunsIn.zero (wcfg b xt yt wl0 none R)
  | cons a rest ih =>
      have ha : nbL a := hfront a (by simp)
      have hrest : allNbL rest := fun x hx => hfront x (by simp [hx])
      obtain ⟨st1, hle1, h1_raw⟩ := ih hrest (a ++ none :: R)
      have h1 := RunsIn.embed (full := skipNonesRProg b (rest.length + 1))
        (p1 := []) (sub := skipNonesRProg b rest.length) (p2 := skip1R (b + 2 * rest.length) (b + 2 * rest.length + 2))
        (lo := b) (hi := b + 2 * rest.length) (lo' := b) (hi' := b + 2 * (rest.length + 1))
        (by simp [skipNonesRProg]) (fun _ h => by simp at h) (by omega) (by omega) h1_raw
      have h2_raw := skip1R_run (b + 2 * rest.length) (b + 2 * rest.length + 2) xt yt a ha (blocksWL rest ++ wl0) R
      have h2 := RunsIn.embed (full := skipNonesRProg b (rest.length + 1))
        (p1 := skipNonesRProg b rest.length) (sub := skip1R (b + 2 * rest.length) (b + 2 * rest.length + 2)) (p2 := [])
        (lo := b + 2 * rest.length) (hi := b + 2 * rest.length + 2) (lo' := b) (hi' := b + 2 * (rest.length + 1))
        (by simp [skipNonesRProg])
        (fun u hu => (skipNonesRProg_q_range b rest.length u hu).2) (by omega) (by omega) h2_raw
      have htot := RunsIn.trans h1 h2
      refine ⟨st1 + (a.length + 2), ?_, ?_⟩
      · simp only [blocksLen]; omega
      · exact RunsIn.cast (by simp [blocksWR, List.append_assoc])
          (by simp [blocksWL, List.append_assoc]; congr 1; try omega) htot

private theorem applyT_wR_bl {q q' : Nat} {d : Option Sym} {b c0 : Sym} {xt yt : Tape}
    (wl wr : List Sym) (hwr : blL wr) :
    applyTrans (mT q q' d Move.R (Option.some b)) (wcfg q xt yt wl c0 wr) =
      wcfg q' xt yt (b :: wl) none wr.tail := by
  simpa [blL_hd hwr] using applyT_wR (q := q) (q' := q') (d := d) (b := b) (c0 := c0) (xt := xt) (yt := yt) wl wr

-- ── 4B. 複製第 2 層元件 `copy2ndProg`（佔 `[b, b + 11)`，出口 `exit`） ────

def copy2ndProg (b exit : Nat) : Program :=
  [ mT b (b + 1) none Move.R (some none),
    mT (b + 1) (b + 2) none Move.L none,
    mT (b + 2) (b + 2) (some (some false)) Move.L none,
    mT (b + 2) (b + 2) (some (some true)) Move.L none,
    mT (b + 2) (b + 3) (some none) Move.L none,
    mT (b + 3) (b + 3) (some (some false)) Move.L none,
    mT (b + 3) (b + 3) (some (some true)) Move.L none,
    mT (b + 3) (b + 4) (some none) Move.L none,
    mT (b + 4) (b + 4) (some (some true)) Move.L none,
    mT (b + 4) (b + 5) (some (some false)) Move.R (some (some true)),
    mT (b + 4) (b + 8) (some none) Move.R none,
    mT (b + 5) (b + 5) (some (some true)) Move.R none,
    mT (b + 5) (b + 6) (some none) Move.R none,
    mT (b + 6) (b + 6) (some (some false)) Move.R none,
    mT (b + 6) (b + 6) (some (some true)) Move.R none,
    mT (b + 6) (b + 7) (some none) Move.R none,
    mT (b + 7) (b + 7) (some (some false)) Move.R none,
    mT (b + 7) (b + 7) (some (some true)) Move.R none,
    mT (b + 7) (b + 1) (some none) Move.R (some (some false)),
    mT (b + 8) (b + 8) (some (some true)) Move.R (some (some false)),
    mT (b + 8) (b + 9) (some none) Move.R none,
    mT (b + 9) (b + 9) (some (some false)) Move.R none,
    mT (b + 9) (b + 9) (some (some true)) Move.R none,
    mT (b + 9) (b + 10) (some none) Move.R none,
    mT (b + 10) (b + 10) (some (some false)) Move.R none,
    mT (b + 10) (b + 10) (some (some true)) Move.R none,
    mT (b + 10) exit (some none) Move.N none ]

theorem copy2ndProg_q_range (b exit : Nat) :
    ∀ t ∈ copy2ndProg b exit, b ≤ t.q ∧ t.q < b + 11 := by
  intro t ht
  simp only [copy2ndProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

private theorem repS_cons_mid (n : Nat) (s : Sym) (L : List Sym) :
    repS n s ++ s :: L = repS (n + 1) s ++ L := by
  rw [← List.singleton_append, ← List.append_assoc, repS_append_single, ← repS_succ]

private theorem copy2ndProg_loop (b exit : Nat) (P_sec : List Sym) (hP : nbL P_sec)
    (xt yt : Tape) (L : List Sym) :
    ∀ (rem done : Nat) (wr : List Sym), blL wr →
      ∃ steps wr', blL wr' ∧
        steps ≤ (rem + 1) * (4 * (done + rem) + 2 * P_sec.length + 12) ∧
        RunsIn (copy2ndProg b exit) b (b + 11) steps
          (wcfg (b + 1) xt yt
            (repS done (some false) ++ none :: P_sec.reverse ++ none ::
              repS done (some true) ++ repS rem (some false) ++ none :: L) none wr)
          (wcfg exit xt yt
            (repS (done + rem) (some false) ++ none :: P_sec.reverse ++ none ::
              repS (done + rem) (some false) ++ none :: L) none wr') := by
  intro rem
  let sub := copy2ndProg b exit
  induction rem with
  | zero =>
      intro done wr hwr
      let tailB := repS done (some true) ++ none :: L
      have h1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
        (applyT_L (q := b + 1) (q' := b + 2) (d := none) (c0 := none) (xt := xt) (yt := yt)
          (repS done (some false) ++ none :: P_sec.reverse ++ none :: tailB) wr)
      have h2 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 2) (s_exit := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        (repS done (some false)) (nbL_repS (by simp)) xt yt (P_sec.reverse ++ none :: tailB) (none :: wr)
      have h3 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 3) (s_exit := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        P_sec.reverse (nbL_reverse hP) xt yt tailB (none :: repS done (some false) ++ none :: wr)
      have h4a := sub_scanL_rep_eq true (sub := sub) (lo := b) (hi := b + 11) (s := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt tailB.tail (none :: P_sec ++ none :: repS done (some false) ++ none :: wr)
        (hd tailB) none L (hd_cons_tail_append (repS done (some true)) none L)
      have h4b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_R (q := b + 4) (q' := b + 8) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          L (repS done (some true) ++ none :: P_sec ++ none :: repS done (some false) ++ none :: wr))
      have h8a := sub_scanR_flip_eq true false (sub := sub) (lo := b) (hi := b + 11) (s := b + 8)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt (none :: L)
        (repS done (some true) ++ none :: P_sec ++ none :: repS done (some false) ++ none :: wr).tail
        (hd (repS done (some true) ++ none :: P_sec ++ none :: repS done (some false) ++ none :: wr))
        none (P_sec ++ none :: repS done (some false) ++ none :: wr)
        (by simpa [List.append_assoc] using
          hd_cons_tail_append (repS done (some true)) none (P_sec ++ none :: repS done (some false) ++ none :: wr))
      have h8b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_R (q := b + 8) (q' := b + 9) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          (repS done (some false) ++ none :: L) (P_sec ++ none :: repS done (some false) ++ none :: wr))
      have h9 := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 9) (s_exit := b + 10)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        P_sec hP xt yt (none :: repS done (some false) ++ none :: L) (repS done (some false) ++ none :: wr)
      have h10 := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 10) (s_exit := exit)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        (repS done (some false)) (nbL_repS (by simp)) xt yt (none :: P_sec.reverse ++ none :: repS done (some false) ++ none :: L) wr
      have hs1 := RunsIn.trans_eq h1 (by simp [List.append_assoc]) h2
      have hs2 := RunsIn.trans_eq hs1 (by simp [repS_reverse, List.append_assoc]) h3
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.reverse_reverse, List.append_assoc]) h4a
      have hs4 := RunsIn.trans_eq hs3 (by simp [List.append_assoc]) h4b
      have hs5 := RunsIn.trans_eq hs4 (by simp [List.append_assoc]) h8a
      have hs6 := RunsIn.trans_eq hs5 (by simp [List.append_assoc]) h8b
      have hs7 := RunsIn.trans_eq hs6 (by simp [List.append_assoc]) h9
      have hs8 := RunsIn.trans_eq hs7 (by simp [List.append_assoc]) h10
      have htot := RunsIn.cast
        (c₁' := wcfg (b + 1) xt yt (repS done (some false) ++ none :: P_sec.reverse ++ none :: repS done (some true) ++ repS 0 (some false) ++ none :: L) none wr)
        (c₂' := wcfg exit xt yt (repS (done + 0) (some false) ++ none :: P_sec.reverse ++ none :: repS (done + 0) (some false) ++ none :: L) none wr)
        (by simp [tailB, repS_zero, List.append_assoc])
        (by simp [repS_reverse, List.append_assoc]) hs8
      refine ⟨_, wr, hwr, ?_, htot⟩
      simp only [repS_length, List.length_reverse]; omega
  | succ rem ih =>
      intro done wr hwr
      let tailB := repS done (some true) ++ some false :: repS rem (some false) ++ none :: L
      have h1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
        (applyT_L (q := b + 1) (q' := b + 2) (d := none) (c0 := none) (xt := xt) (yt := yt)
          (repS done (some false) ++ none :: P_sec.reverse ++ none :: tailB) wr)
      have h2 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 2) (s_exit := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        (repS done (some false)) (nbL_repS (by simp)) xt yt (P_sec.reverse ++ none :: tailB) (none :: wr)
      have h3 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 3) (s_exit := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        P_sec.reverse (nbL_reverse hP) xt yt tailB (none :: repS done (some false) ++ none :: wr)
      have h4a := sub_scanL_rep_eq true (sub := sub) (lo := b) (hi := b + 11) (s := b + 4)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt tailB.tail (none :: P_sec ++ none :: repS done (some false) ++ none :: wr)
        (hd tailB) (some false) (repS rem (some false) ++ none :: L)
        (by simpa [tailB, List.append_assoc] using
          hd_cons_tail_append (repS done (some true)) (some false) (repS rem (some false) ++ none :: L))
      have h4b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_false _ _)])
        (applyT_wR (q := b + 4) (q' := b + 5) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt)
          (repS rem (some false) ++ none :: L) (repS done (some true) ++ none :: P_sec ++ none :: repS done (some false) ++ none :: wr))
      have h5a := sub_scanR_rep_eq true (sub := sub) (lo := b) (hi := b + 11) (s := b + 5)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt (some true :: repS rem (some false) ++ none :: L)
        (repS done (some true) ++ none :: P_sec ++ none :: repS done (some false) ++ none :: wr).tail
        (hd (repS done (some true) ++ none :: P_sec ++ none :: repS done (some false) ++ none :: wr))
        none (P_sec ++ none :: repS done (some false) ++ none :: wr)
        (by simpa [List.append_assoc] using
          hd_cons_tail_append (repS done (some true)) none (P_sec ++ none :: repS done (some false) ++ none :: wr))
      have h5b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_R (q := b + 5) (q' := b + 6) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          (repS done (some true) ++ some true :: repS rem (some false) ++ none :: L)
          (P_sec ++ none :: repS done (some false) ++ none :: wr))
      have h6 := scanR_toR_rule (sub := sub) (lo := b) (hi := b + 11) (s := b + 6) (s_exit := b + 7)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        P_sec hP xt yt (none :: repS done (some true) ++ some true :: repS rem (some false) ++ none :: L)
        (repS done (some false) ++ none :: wr)
      have h7a := sub_scanR_eq (sub := sub) (lo := b) (hi := b + 11) (s := b + 7)
        (by omega) (by omega)
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub copy2ndProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (repS done (some false)) (nbL_repS (by simp)) xt yt
        (none :: P_sec.reverse ++ none :: repS done (some true) ++ some true :: repS rem (some false) ++ none :: L)
        (repS done (some false) ++ none :: wr).tail
        (hd (repS done (some false) ++ none :: wr)) none wr
        (hd_cons_tail_append (repS done (some false)) none wr)
      have h7b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 11) (by omega) (by omega)
        (by unfold sub copy2ndProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_wR_bl (q := b + 7) (q' := b + 1) (d := some none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
          ((repS done (some false)).reverse ++ none :: P_sec.reverse ++ none :: repS done (some true) ++ some true :: repS rem (some false) ++ none :: L)
          wr hwr)
      have hs1 := RunsIn.trans_eq h1 (by simp [List.append_assoc]) h2
      have hs2 := RunsIn.trans_eq hs1 (by simp [repS_reverse, List.append_assoc]) h3
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.reverse_reverse, List.append_assoc]) h4a
      have hs4 := RunsIn.trans_eq hs3 (by simp [List.append_assoc]) h4b
      have hs5 := RunsIn.trans_eq hs4 (by simp [List.append_assoc]) h5a
      have hs6 := RunsIn.trans_eq hs5 (by simp [List.append_assoc]) h5b
      have hs7 := RunsIn.trans_eq hs6 (by simp [List.append_assoc]) h6
      have hs8 := RunsIn.trans_eq hs7 (by simp [List.append_assoc]) h7a
      have hs9 := RunsIn.trans_eq hs8 (by simp [List.append_assoc]) h7b
      obtain ⟨st_rec, wr', hwr'_bl, hle_rec, hrec⟩ := ih (done + 1) wr.tail (blL_tail hwr)
      have hstep_cast : RunsIn sub b (b + 11) _
          (wcfg (b + 1) xt yt
            (repS done (some false) ++ none :: P_sec.reverse ++ none ::
              repS done (some true) ++ repS (rem + 1) (some false) ++ none :: L) none wr)
          (wcfg (b + 1) xt yt
            (repS (done + 1) (some false) ++ none :: P_sec.reverse ++ none ::
              repS (done + 1) (some true) ++ repS rem (some false) ++ none :: L) none wr.tail) :=
        RunsIn.cast
          (by simp [tailB, repS_succ, List.append_assoc])
          (by simp [repS_reverse, repS_succ, repS_cons_mid, List.append_assoc]) hs9
      have htot := RunsIn.trans hstep_cast hrec
      have htot_cast := RunsIn.cast rfl (by rw [show done + 1 + rem = done + (rem + 1) by omega]) htot
      refine ⟨_, wr', hwr'_bl, ?_, htot_cast⟩
      · have hsum_eq : done + 1 + rem = done + (rem + 1) := by omega
        rw [hsum_eq] at hle_rec
        have hmul : (rem + 1 + 1) * (4 * (done + (rem + 1)) + 2 * P_sec.length + 12) =
            (4 * (done + (rem + 1)) + 2 * P_sec.length + 12) +
              (rem + 1) * (4 * (done + (rem + 1)) + 2 * P_sec.length + 12) := by
          rw [Nat.succ_mul, Nat.add_comm]
        simp only [repS_length, List.length_reverse]
        omega

theorem copy2ndProg_run (b exit : Nat) (P_sec : List Sym) (hP : nbL P_sec)
    (B : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ steps wr', blL wr' ∧
      steps ≤ (B + 1) * (4 * B + 2 * P_sec.length + 12) + 1 ∧
      RunsIn (copy2ndProg b exit) b (b + 11) steps
        (wcfg b xt yt (P_sec.reverse ++ none :: repS B (some false) ++ none :: L) none wr)
        (wcfg exit xt yt (repS B (some false) ++ none :: P_sec.reverse ++ none :: repS B (some false) ++ none :: L) none wr') := by
  have h0 := RunsIn.singleW (sub := copy2ndProg b exit) (lo := b) (hi := b + 11) (by omega) (by omega)
    (by unfold copy2ndProg; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_wR_bl (q := b) (q' := b + 1) (d := none) (b := none) (c0 := none) (xt := xt) (yt := yt)
      (P_sec.reverse ++ none :: repS B (some false) ++ none :: L) wr hwr)
  obtain ⟨st, wr', hwr'_bl, hle, hloop⟩ := copy2ndProg_loop b exit P_sec hP xt yt L B 0 wr.tail (blL_tail hwr)
  have htot := RunsIn.trans_eq h0 (by simp [repS_zero, List.append_assoc]) hloop
  refine ⟨1 + st, wr', hwr'_bl, ?_, ?_⟩
  · simp at hle; omega
  · simpa [Nat.zero_add] using htot

-- ── 4C. Pair-Marked 計數器 `pairCountProg` ─────────────────────────────────

def encUnmarked (bs : List Bool) : List Sym := bs.flatMap (fun b => [some true, some b])
def encMarked (bs : List Bool) : List Sym := bs.flatMap (fun b => [some false, some b])

theorem nbL_encUnmarked (bs : List Bool) : nbL (encUnmarked bs) :=
  nbL_flatMap bs _ (fun b => by simp [nbL])

theorem nbL_encMarked (bs : List Bool) : nbL (encMarked bs) :=
  nbL_flatMap bs _ (fun b => by simp [nbL])

theorem encUnmarked_len (bs : List Bool) : (encUnmarked bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
      simp only [encUnmarked, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

theorem encMarked_len (bs : List Bool) : (encMarked bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
      simp only [encMarked, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

def pairCountWidth (d : Nat) : Nat := 6 * d + 13

def pairCountProg (b d exit : Nat) : Program :=
  let s1 := b + 2 * d + 2
  let sR1 := s1 + 5
  let sInc := sR1 + 2 * d + 2
  let sR2 := sInc + 1
  let sEnd := sR2 + 2 * d + 2
  skipNonesLProg b (d + 1) ++
  [ mT s1 (s1 + 1) none Move.L none,
    mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
    mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
    mT (s1 + 1) (s1 + 4) (some none) Move.R none,
    mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
    mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
    mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
    mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
    mT (s1 + 3) sR1 (some none) Move.N none,
    mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
    mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
    mT (s1 + 4) sR2 (some none) Move.N none ] ++
  skipNonesRProg sR1 (d + 1) ++
  [ mT sInc b none Move.R (some (some false)) ] ++
  skipNonesRProg sR2 (d + 1) ++
  [ mT sEnd exit none Move.N none ]

theorem pairCountProg_q_range (b d exit : Nat) :
    ∀ t ∈ pairCountProg b d exit, b ≤ t.q ∧ t.q < b + pairCountWidth d := by
  intro t ht
  unfold pairCountProg at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((ht | ht) | ht) | ht) | ht) | ht
  · have := skipNonesLProg_q_range b (d + 1) t ht; simp [pairCountWidth]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [mT_q, pairCountWidth]; try omega)
  · have := skipNonesRProg_q_range (b + 2 * d + 2 + 5) (d + 1) t ht; simp [pairCountWidth]; omega
  · simp only [List.mem_singleton] at ht; subst ht; simp [mT_q, pairCountWidth]; omega
  · have := skipNonesRProg_q_range (b + 2 * d + 2 + 5 + 2 * d + 2 + 1) (d + 1) t ht; simp [pairCountWidth]; omega
  · simp only [List.mem_singleton] at ht; subst ht; simp [mT_q, pairCountWidth]; omega

private theorem pairCount_skipMarkedL {sub : Program} {lo hi s1 : Nat}
    (hlo : lo ≤ s1 + 1) (hhi : s1 + 2 < hi)
    (h1F : ∀ x y l r, firstMatch sub (wcfg (s1 + 1) x y l (some false) r) = some (mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none))
    (h1T : ∀ x y l r, firstMatch sub (wcfg (s1 + 1) x y l (some true) r) = some (mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none))
    (h2F : ∀ x y l r, firstMatch sub (wcfg (s1 + 2) x y l (some false) r) = some (mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none)) :
    ∀ (done : List Bool) (xt yt : Tape) (rest wr : List Sym) (l0 : Sym),
      RunsIn sub lo hi (2 * done.length)
        (wcfg (s1 + 1) xt yt (((encMarked done).reverse ++ l0 :: rest).tail) (hd ((encMarked done).reverse ++ l0 :: rest)) wr)
        (wcfg (s1 + 1) xt yt rest l0 (encMarked done ++ wr)) := by
  intro done
  induction done using list_snoc_ind with
  | hnil =>
      intro xt yt rest wr l0
      simpa [encMarked, hd] using RunsIn.zero (wcfg (s1 + 1) xt yt rest l0 wr)
  | hsnoc done b ih =>
      intro xt yt rest wr l0
      have hrev : (encMarked (done ++ [b])).reverse = some b :: some false :: (encMarked done).reverse := by
        simp [encMarked, List.flatMap_append, List.flatMap_cons]
      have h1 : RunsIn sub lo hi 1
          (wcfg (s1 + 1) xt yt (some false :: (encMarked done).reverse ++ l0 :: rest) (some b) wr)
          (wcfg (s1 + 2) xt yt ((encMarked done).reverse ++ l0 :: rest) (some false) (some b :: wr)) := by
        cases b
        · exact RunsIn.singleW hlo (by omega) (h1F xt yt _ wr)
            (applyT_L (q := s1 + 1) (q' := s1 + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) _ wr)
        · exact RunsIn.singleW hlo (by omega) (h1T xt yt _ wr)
            (applyT_L (q := s1 + 1) (q' := s1 + 2) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt) _ wr)
      have h2 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) (by omega) hhi
        (h2F xt yt ((encMarked done).reverse ++ l0 :: rest) (some b :: wr))
        (applyT_L (q := s1 + 2) (q' := s1 + 1) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
          ((encMarked done).reverse ++ l0 :: rest) (some b :: wr))
      have hrec := ih xt yt rest (some false :: some b :: wr) l0
      have htot := RunsIn.trans (RunsIn.trans h1 h2) hrec
      have henc : encMarked (done ++ [b]) = encMarked done ++ [some false, some b] := by
        simp [encMarked, List.flatMap_append, List.flatMap_cons]
      have hlen : 1 + 1 + 2 * done.length = 2 * (done ++ [b]).length := by simp; omega
      rw [hlen] at htot
      exact RunsIn.cast (by simp [hrev, hd, List.append_assoc]) (by simp [henc, List.append_assoc]) htot

private theorem pairCountProg_loop (b d exit : Nat) (front : List (List Sym)) (hfront : allNbL front)
    (hd_eq : front.length = d) (xt yt : Tape) (wlRest : List Sym) :
    ∀ (rem done : List Bool) (acc : Nat) (wr : List Sym), blL wr →
      ∃ steps wr', blL wr' ∧
        steps ≤ (rem.length + 1) * (4 * (acc + rem.length + blocksLen front + 2 * (rem.length + done.length)) + 20) ∧
        RunsIn (pairCountProg b d exit) b (b + pairCountWidth d) steps
          (wcfg b xt yt
            (blocksWL (repS acc (some false) :: front) ++
              (encMarked done).reverse ++ (encUnmarked rem).reverse ++ none :: wlRest) none wr)
          (wcfg exit xt yt
            (blocksWL (repS (acc + rem.length) (some false) :: front) ++
              (encMarked (rem ++ done)).reverse ++ none :: wlRest) none wr') := by
  intro rem
  let sub := pairCountProg b d exit
  let s1 := b + 2 * d + 2
  let sR1 := s1 + 5
  let sInc := sR1 + 2 * d + 2
  let sR2 := sInc + 1
  let sEnd := sR2 + 2 * d + 2
  have hmid_fm : ∀ (st : Nat) (c : Config) (tr : Trans),
      s1 ≤ st → st < s1 + 5 → c.q = st →
      firstMatch
        [ mT s1 (s1 + 1) none Move.L none,
          mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
          mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
          mT (s1 + 1) (s1 + 4) (some none) Move.R none,
          mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
          mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
          mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
          mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
          mT (s1 + 3) sR1 (some none) Move.N none,
          mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
          mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
          mT (s1 + 4) sR2 (some none) Move.N none ] c = some tr →
      firstMatch sub c = some tr := by
    intro st c tr hst1 hst2 hcq hfm
    unfold sub pairCountProg
    dsimp only [s1, sR1, sInc, sR2, sEnd] at hfm ⊢
    simp only [List.append_assoc]
    refine Eq.trans (fm_skip (prog := skipNonesLProg b (d + 1)) ?_) (firstMatch_append_left hfm)
    intro u hu hq
    have := skipNonesLProg_q_range b (d + 1) u hu
    omega
  have h1F : ∀ x y l r, firstMatch sub (wcfg (s1 + 1) x y l (some false) r) = some (mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none) := by
    intro x y l r; apply hmid_fm (s1 + 1) _ _ (by omega) (by omega) rfl
    skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]
  have h1T : ∀ x y l r, firstMatch sub (wcfg (s1 + 1) x y l (some true) r) = some (mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none) := by
    intro x y l r; apply hmid_fm (s1 + 1) _ _ (by omega) (by omega) rfl
    skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)]
  have h2F : ∀ x y l r, firstMatch sub (wcfg (s1 + 2) x y l (some false) r) = some (mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none) := by
    intro x y l r; apply hmid_fm (s1 + 2) _ _ (by omega) (by omega) rfl
    skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]
  induction rem using list_snoc_ind with
  | hnil =>
      intro done acc wr hwr
      let topFront := repS acc (some false) :: front
      have htf_len : topFront.length = d + 1 := by simp [topFront, hd_eq]
      have htf_nb : allNbL topFront := allNbL_cons (nbL_repS (by simp)) hfront
      obtain ⟨stL, hleL, hL_raw⟩ := skipNonesLProg_run b topFront htf_nb xt yt
        ((encMarked done).reverse ++ none :: wlRest) wr
      have hL : RunsIn sub b (b + pairCountWidth d) stL
          (wcfg b xt yt (blocksWL topFront ++ (encMarked done).reverse ++ none :: wlRest) none wr)
          (wcfg s1 xt yt ((encMarked done).reverse ++ none :: wlRest) none (blocksWR topFront ++ wr)) := by
        have hm := RunsIn.embed (full := sub)
          (p1 := []) (sub := skipNonesLProg b (d + 1))
          (p2 := [ mT s1 (s1 + 1) none Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
            mT (s1 + 1) (s1 + 4) (some none) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
            mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
            mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
            mT (s1 + 3) sR1 (some none) Move.N none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sR2 (some none) Move.N none ] ++
            skipNonesRProg sR1 (d + 1) ++ [mT sInc b none Move.R (some (some false))] ++
            skipNonesRProg sR2 (d + 1) ++ [mT sEnd exit none Move.N none])
          (lo := b) (hi := b + 2 * (d + 1)) (lo' := b) (hi' := b + pairCountWidth d)
          (by simp [sub, pairCountProg, s1, sR1, sInc, sR2, sEnd, List.append_assoc])
          (fun _ h => by simp at h) (by omega) (by simp [pairCountWidth]; omega)
          (by simpa [htf_len] using hL_raw)
        exact RunsIn.cast (by simp [List.append_assoc]) (by dsimp [s1]; congr 1; try omega) hm
      have hStep1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairCountWidth d)
        (by omega) (by dsimp [s1, pairCountWidth]; omega)
        (hmid_fm s1 _ _ (by omega) (by omega) rfl (by rw [firstMatch_pos _ _ _ (enT_any _ _)]))
        (applyT_L (q := s1) (q' := s1 + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          ((encMarked done).reverse ++ none :: wlRest) (blocksWR topFront ++ wr))
      have hSkip := pairCount_skipMarkedL (sub := sub) (lo := b) (hi := b + pairCountWidth d) (s1 := s1)
        (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega) h1F h1T h2F
        done xt yt wlRest (none :: blocksWR topFront ++ wr) none
      have hHitNone := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairCountWidth d)
        (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega)
        (hmid_fm (s1 + 1) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)]))
        (applyT_R (q := s1 + 1) (q' := s1 + 4) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          wlRest (encMarked done ++ none :: blocksWR topFront ++ wr))
      have hBack := scanR_toN_rule (sub := sub) (lo := b) (hi := b + pairCountWidth d) (s := s1 + 4) (s_exit := sR2)
        (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega)
        (fun x y l r => hmid_fm (s1 + 4) _ _ (by omega) (by omega) rfl (by skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]))
        (fun x y l r => hmid_fm (s1 + 4) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)]))
        (fun x y l r => hmid_fm (s1 + 4) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)]))
        (encMarked done) (nbL_encMarked done) xt yt (none :: wlRest) (blocksWR topFront ++ wr)
      obtain ⟨stR, hleR, hR_raw⟩ := skipNonesRProg_run sR2 topFront htf_nb xt yt
        ((encMarked done).reverse ++ none :: wlRest) wr
      have hR := RunsIn.embed (full := sub)
        (p1 := skipNonesLProg b (d + 1) ++
          [ mT s1 (s1 + 1) none Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
            mT (s1 + 1) (s1 + 4) (some none) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
            mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
            mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
            mT (s1 + 3) sR1 (some none) Move.N none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sR2 (some none) Move.N none ] ++
          skipNonesRProg sR1 (d + 1) ++ [mT sInc b none Move.R (some (some false))])
        (sub := skipNonesRProg sR2 (d + 1)) (p2 := [mT sEnd exit none Move.N none])
        (lo := sR2) (hi := sEnd) (lo' := b) (hi' := b + pairCountWidth d)
        (by simp [sub, pairCountProg, s1, sR1, sInc, sR2, sEnd, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
          rcases hu with ((hu | hu) | hu) | hu
          · have := skipNonesLProg_q_range b (d + 1) u hu; simp [sR2, sInc, sR1, s1]; omega
          · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [mT_q, sR2, sInc, sR1, s1]; try omega)
          · have := skipNonesRProg_q_range sR1 (d + 1) u hu; simp [sR2, sInc, sR1, s1]; omega
          · subst hu; simp [mT_q, sR2, sInc, sR1, s1])
        (by simp [sR2, sInc, sR1, s1]; omega) (by simp [sEnd, sR2, sInc, sR1, s1, pairCountWidth]; omega)
        (by simpa [htf_len, sEnd, sR2, sInc, sR1, s1, Nat.mul_add, Nat.add_assoc] using hR_raw)
      have hExit := RunsIn.embed (full := sub)
        (p1 := skipNonesLProg b (d + 1) ++
          [ mT s1 (s1 + 1) none Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
            mT (s1 + 1) (s1 + 4) (some none) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
            mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
            mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
            mT (s1 + 3) sR1 (some none) Move.N none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sR2 (some none) Move.N none ] ++
          skipNonesRProg sR1 (d + 1) ++ [mT sInc b none Move.R (some (some false))] ++
          skipNonesRProg sR2 (d + 1))
        (sub := [mT sEnd exit none Move.N none]) (p2 := [])
        (lo := sEnd) (hi := sEnd + 1) (lo' := b) (hi' := b + pairCountWidth d)
        (by simp [sub, pairCountProg, s1, sR1, sInc, sR2, sEnd, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
          rcases hu with (((hu | hu) | hu) | hu) | hu
          · have := skipNonesLProg_q_range b (d + 1) u hu; simp [sEnd, sR2, sInc, sR1, s1]; omega
          · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [mT_q, sEnd, sR2, sInc, sR1, s1]; try omega)
          · have := skipNonesRProg_q_range sR1 (d + 1) u hu; simp [sEnd, sR2, sInc, sR1, s1]; omega
          · subst hu; simp [mT_q, sEnd, sR2, sInc, sR1, s1]; omega
          · have := skipNonesRProg_q_range sR2 (d + 1) u hu; simp [sEnd, sR2, sInc, sR1, s1]; omega)
        (by simp [sEnd, sR2, sInc, sR1, s1]; omega) (by simp [sEnd, sR2, sInc, sR1, s1, pairCountWidth]; omega)
        (RunsIn.singleW (by omega) (by omega)
          (by rw [firstMatch_pos _ _ _ (enT_any _ _)])
          (applyT_N (q := sEnd) (q' := exit) (d := none) (c0 := none) (xt := xt) (yt := yt)
            (blocksWL topFront ++ (encMarked done).reverse ++ none :: wlRest) wr))
      have hs1 := RunsIn.trans hL hStep1
      have hs2 := RunsIn.trans_eq hs1 (by simp [List.append_assoc]) hSkip
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.append_assoc]) hHitNone
      have hs4 := RunsIn.trans_eq hs3 (by simp [List.append_assoc]) hBack
      have hs5 := RunsIn.trans_eq hs4 (by dsimp [sR2, sInc, sR1, s1]; congr 1; try omega) hR
      have hs6 := RunsIn.trans_eq hs5 (by dsimp [sEnd, sR2, sInc, sR1, s1]; simp only [List.append_assoc]; congr 1; omega) hExit
      refine ⟨stL + 1 + 2 * done.length + 1 + ((encMarked done).length + 1) + stR + 1, wr, hwr, ?_, ?_⟩
      · simp only [topFront, blocksLen, repS_length, encMarked_len, List.length_nil] at hleL hleR ⊢
        omega
      · exact RunsIn.cast (by simp [topFront, encUnmarked, List.append_assoc])
          (by simp [topFront, List.append_assoc]) hs6
  | hsnoc rem b_bit ih =>
      intro done acc wr hwr
      let topFront := repS acc (some false) :: front
      have htf_len : topFront.length = d + 1 := by simp [topFront, hd_eq]
      have htf_nb : allNbL topFront := allNbL_cons (nbL_repS (by simp)) hfront
      have hUnm : (encUnmarked (rem ++ [b_bit])).reverse = some b_bit :: some true :: (encUnmarked rem).reverse := by
        simp [encUnmarked, List.flatMap_append, List.flatMap_cons]
      have hMk : (encMarked (b_bit :: done)).reverse = (encMarked done).reverse ++ [some b_bit, some false] := by
        simp [encMarked, List.flatMap_cons]
      let secTail := (encUnmarked rem).reverse ++ none :: wlRest
      obtain ⟨stL, hleL, hL_raw⟩ := skipNonesLProg_run b topFront htf_nb xt yt
        ((encMarked done).reverse ++ some b_bit :: some true :: secTail) wr
      have hL : RunsIn sub b (b + pairCountWidth d) stL
          (wcfg b xt yt (blocksWL topFront ++ (encMarked done).reverse ++ some b_bit :: some true :: secTail) none wr)
          (wcfg s1 xt yt ((encMarked done).reverse ++ some b_bit :: some true :: secTail) none (blocksWR topFront ++ wr)) := by
        have hm := RunsIn.embed (full := sub)
          (p1 := []) (sub := skipNonesLProg b (d + 1))
          (p2 := [ mT s1 (s1 + 1) none Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
            mT (s1 + 1) (s1 + 4) (some none) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
            mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
            mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
            mT (s1 + 3) sR1 (some none) Move.N none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sR2 (some none) Move.N none ] ++
            skipNonesRProg sR1 (d + 1) ++ [mT sInc b none Move.R (some (some false))] ++
            skipNonesRProg sR2 (d + 1) ++ [mT sEnd exit none Move.N none])
          (lo := b) (hi := b + 2 * (d + 1)) (lo' := b) (hi' := b + pairCountWidth d)
          (by simp [sub, pairCountProg, s1, sR1, sInc, sR2, sEnd, List.append_assoc])
          (fun _ h => by simp at h) (by omega) (by simp [pairCountWidth]; omega)
          (by simpa [htf_len] using hL_raw)
        exact RunsIn.cast (by simp [List.append_assoc]) (by dsimp [s1]; congr 1; try omega) hm
      have hStep1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairCountWidth d)
        (by omega) (by dsimp [s1, pairCountWidth]; omega)
        (hmid_fm s1 _ _ (by omega) (by omega) rfl (by rw [firstMatch_pos _ _ _ (enT_any _ _)]))
        (applyT_L (q := s1) (q' := s1 + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          ((encMarked done).reverse ++ some b_bit :: some true :: secTail) (blocksWR topFront ++ wr))
      have hSkip := pairCount_skipMarkedL (sub := sub) (lo := b) (hi := b + pairCountWidth d) (s1 := s1)
        (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega) h1F h1T h2F
        done xt yt (some true :: secTail) (none :: blocksWR topFront ++ wr) (some b_bit)
      have hSkipBit : RunsIn sub b (b + pairCountWidth d) 1
          (wcfg (s1 + 1) xt yt (some true :: secTail) (some b_bit) (encMarked done ++ none :: blocksWR topFront ++ wr))
          (wcfg (s1 + 2) xt yt secTail (some true) (some b_bit :: encMarked done ++ none :: blocksWR topFront ++ wr)) := by
        cases b_bit
        · exact RunsIn.singleW (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega)
            (h1F xt yt _ _)
            (applyT_L (q := s1 + 1) (q' := s1 + 2) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) _ _)
        · exact RunsIn.singleW (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega)
            (h1T xt yt _ _)
            (applyT_L (q := s1 + 1) (q' := s1 + 2) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt) _ _)
      have hFlip := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairCountWidth d)
        (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega)
        (hmid_fm (s1 + 2) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true _ _)]))
        (applyT_wR (q := s1 + 2) (q' := s1 + 3) (d := some (some true)) (b := some false) (c0 := some true) (xt := xt) (yt := yt)
          secTail (some b_bit :: encMarked done ++ none :: blocksWR topFront ++ wr))
      have hBack := scanR_toN_rule (sub := sub) (lo := b) (hi := b + pairCountWidth d) (s := s1 + 3) (s_exit := sR1)
        (by simp [s1]; omega) (by simp [s1, pairCountWidth]; omega)
        (fun x y l r => hmid_fm (s1 + 3) _ _ (by omega) (by omega) rfl (by skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]))
        (fun x y l r => hmid_fm (s1 + 3) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)]))
        (fun x y l r => hmid_fm (s1 + 3) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)]))
        (some b_bit :: encMarked done) (nbL_cons (by simp) _ (nbL_encMarked done)) xt yt
        (some false :: secTail) (blocksWR topFront ++ wr)
      obtain ⟨stR, hleR, hR_raw⟩ := skipNonesRProg_run sR1 topFront htf_nb xt yt
        ((encMarked (b_bit :: done)).reverse ++ secTail) wr
      have hR := RunsIn.embed (full := sub)
        (p1 := skipNonesLProg b (d + 1) ++
          [ mT s1 (s1 + 1) none Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
            mT (s1 + 1) (s1 + 4) (some none) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
            mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
            mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
            mT (s1 + 3) sR1 (some none) Move.N none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sR2 (some none) Move.N none ])
        (sub := skipNonesRProg sR1 (d + 1))
        (p2 := [mT sInc b none Move.R (some (some false))] ++ skipNonesRProg sR2 (d + 1) ++ [mT sEnd exit none Move.N none])
        (lo := sR1) (hi := sInc) (lo' := b) (hi' := b + pairCountWidth d)
        (by simp [sub, pairCountProg, s1, sR1, sInc, sR2, sEnd, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with hu | hu
          · have := skipNonesLProg_q_range b (d + 1) u hu; simp [sR1, s1]; omega
          · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [mT_q, sR1, s1]; try omega))
        (by simp [sR1, s1]; omega) (by simp [sInc, sR1, s1, pairCountWidth]; omega)
        (by simpa [htf_len, sInc, sR1, s1, Nat.mul_add, Nat.add_assoc] using hR_raw)
      have hInc := RunsIn.embed (full := sub)
        (p1 := skipNonesLProg b (d + 1) ++
          [ mT s1 (s1 + 1) none Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some false)) Move.L none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.L none,
            mT (s1 + 1) (s1 + 4) (some none) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.L none,
            mT (s1 + 2) (s1 + 3) (some (some true)) Move.R (some (some false)),
            mT (s1 + 3) (s1 + 3) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 3) (some (some true)) Move.R none,
            mT (s1 + 3) sR1 (some none) Move.N none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sR2 (some none) Move.N none ] ++
          skipNonesRProg sR1 (d + 1))
        (sub := [mT sInc b none Move.R (some (some false))])
        (p2 := skipNonesRProg sR2 (d + 1) ++ [mT sEnd exit none Move.N none])
        (lo := sInc) (hi := sInc + 1) (lo' := b) (hi' := b + pairCountWidth d)
        (by simp [sub, pairCountProg, s1, sR1, sInc, sR2, sEnd, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (hu | hu) | hu
          · have := skipNonesLProg_q_range b (d + 1) u hu; simp [sInc, sR1, s1]; omega
          · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [mT_q, sInc, sR1, s1]; try omega)
          · have := skipNonesRProg_q_range sR1 (d + 1) u hu; simp [sInc, sR1, s1]; omega)
        (by simp [sInc, sR1, s1]; omega) (by simp [sInc, sR1, s1, pairCountWidth]; omega)
        (RunsIn.singleW (by omega) (by omega)
          (by rw [firstMatch_pos _ _ _ (enT_any _ _)])
          (applyT_wR_bl (q := sInc) (q' := b) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
            (blocksWL topFront ++ (encMarked (b_bit :: done)).reverse ++ secTail) wr hwr))
      have hs1 := RunsIn.trans hL hStep1
      have hs2 := RunsIn.trans_eq hs1 (by simp [List.append_assoc]) hSkip
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.append_assoc]) hSkipBit
      have hs4 := RunsIn.trans_eq hs3 (by simp [List.append_assoc]) hFlip
      have hs5 := RunsIn.trans_eq hs4 (by simp [hd, List.append_assoc]) hBack
      have hs6 := RunsIn.trans_eq hs5 (by rw [hMk]; dsimp [sR1, s1]; simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]; congr 1; try omega) hR
      have hs7 := RunsIn.trans_eq hs6 (by dsimp [sInc, sR1, s1]; simp only [List.append_assoc]; congr 1; try omega) hInc
      obtain ⟨st_rec, wr', hwr'_bl, hle_rec, hrec⟩ := ih (b_bit :: done) (acc + 1) wr.tail (blL_tail hwr)
      have hstep_cast : RunsIn sub b (b + pairCountWidth d) _
          (wcfg b xt yt (blocksWL (repS acc (some false) :: front) ++ (encMarked done).reverse ++ (encUnmarked (rem ++ [b_bit])).reverse ++ none :: wlRest) none wr)
          (wcfg b xt yt (blocksWL (repS (acc + 1) (some false) :: front) ++ (encMarked (b_bit :: done)).reverse ++ (encUnmarked rem).reverse ++ none :: wlRest) none wr.tail) :=
        RunsIn.cast (by simp [topFront, hUnm, secTail, List.append_assoc])
          (by
            have hrep : (repS (acc + 1) (some false)).reverse = some false :: (repS acc (some false)).reverse := by
              rw [repS_reverse, repS_reverse, repS_succ]
            simp [topFront, blocksWL, hrep, secTail, List.append_assoc]) hs7
      have htot := RunsIn.trans hstep_cast hrec
      refine ⟨(stL + 1 + 2 * done.length + 1 + 1 + ((some b_bit :: encMarked done).length + 1) + stR + 1) + st_rec,
        wr', hwr'_bl, ?_, ?_⟩
      · let B := 4 * (acc + (rem ++ [b_bit]).length + blocksLen front + 2 * ((rem ++ [b_bit]).length + done.length)) + 20
        have hB_eq : 4 * (acc + 1 + rem.length + blocksLen front + 2 * (rem.length + (b_bit :: done).length)) + 20 = B := by
          simp only [B, List.length_append, List.length_cons, List.length_nil]; omega
        rw [hB_eq] at hle_rec
        have hmul : ((rem ++ [b_bit]).length + 1) * B = B + (rem.length + 1) * B := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [Nat.succ_mul, Nat.add_comm]
        have hle_step : stL + 1 + 2 * done.length + 1 + 1 + ((some b_bit :: encMarked done).length + 1) + stR + 1 ≤ B := by
          dsimp only [B]
          simp only [topFront, blocksLen, repS_length, encMarked_len, List.length_cons, List.length_append, List.length_nil] at hleL hleR ⊢
          omega
        exact Nat.le_trans (Nat.add_le_add hle_step hle_rec) (by rw [hmul]; exact Nat.le_refl _)
      · exact RunsIn.cast rfl (by simp [show acc + 1 + rem.length = acc + (rem ++ [b_bit]).length by simp; omega, List.append_assoc]) htot

theorem pairCountProg_run (b d exit : Nat) (front : List (List Sym)) (hfront : allNbL front)
    (hd_eq : front.length = d) (bs : List Bool) (acc : Nat)
    (xt yt : Tape) (wlRest wr : List Sym) (hwr : blL wr) :
    ∃ steps wr', blL wr' ∧
      steps ≤ (bs.length + 1) * (4 * (acc + bs.length + blocksLen front + 2 * bs.length) + 20) ∧
      RunsIn (pairCountProg b d exit) b (b + pairCountWidth d) steps
        (wcfg b xt yt (blocksWL (repS acc (some false) :: front ++ [encUnmarked bs]) ++ wlRest) none wr)
        (wcfg exit xt yt (blocksWL (repS (acc + bs.length) (some false) :: front ++ [encMarked bs]) ++ wlRest) none wr') := by
  obtain ⟨st, wr', hwr'_bl, hle, hrun⟩ := pairCountProg_loop b d exit front hfront hd_eq xt yt wlRest bs [] acc wr hwr
  refine ⟨st, wr', hwr'_bl, by simpa using hle, ?_⟩
  exact RunsIn.cast
    (by simp [blocksWL_append, blocksWL, encMarked, List.append_assoc])
    (by simp [blocksWL_append, blocksWL, List.append_assoc]) hrun

-- ── 4D. Pair-Marked 正向 RO 輸出器 `pairEmitROBitsProg` ──────────────────────

private theorem blocksWR_append (a b : List (List Sym)) :
    blocksWR (a ++ b) = blocksWR b ++ blocksWR a := by
  induction a with
  | nil => simp [blocksWR]
  | cons x r ih => simp [blocksWR, ih, List.append_assoc]

private theorem encUnmarked_append (a b : List Bool) :
    encUnmarked (a ++ b) = encUnmarked a ++ encUnmarked b := by
  simp [encUnmarked, List.flatMap_append]

private theorem encRO_zero_encBits_cons (b : Bool) (r : List Bool) :
    encRO 0 (encBits (b :: r)) = [some true, some true, some true, some b] ++ encRO 0 (encBits r) := by
  simp [encRO, repS_zero, encBits, List.flatMap_cons]

def pairEmitWidth (d : Nat) : Nat := 8 * d + 27

def pairEmitROBitsProg (b d exit : Nat) : Program :=
  let s1 := b + 2 * (d + 2)
  let sRF := s1 + 6
  let sWF := sRF + 2 * (d + 1)
  let sBackF := sWF + 4
  let sRT := sBackF + 1
  let sWT := sRT + 2 * (d + 1)
  let sBackT := sWT + 4
  let sREnd := sBackT + 1
  let sEnd := sREnd + 2 * (d + 1)
  skipNonesLProg b (d + 2) ++
  [ mT s1 (s1 + 1) none Move.R none,
    mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
    mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
    mT (s1 + 1) sREnd (some none) Move.N none,
    mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
    mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
    mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
    mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
    mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
    mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
    mT (s1 + 4) sRF (some none) Move.N none,
    mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
    mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
    mT (s1 + 5) sRT (some none) Move.N none ] ++
  skipNonesRProg sRF (d + 1) ++
  wseqProg [some true, some true, some true, some false] sWF ++
  [ mT sBackF b none Move.N none ] ++
  skipNonesRProg sRT (d + 1) ++
  wseqProg [some true, some true, some true, some true] sWT ++
  [ mT sBackT b none Move.N none ] ++
  skipNonesRProg sREnd (d + 1) ++
  [ mT sEnd exit none Move.N none ]

theorem pairEmitROBitsProg_q_range (b d exit : Nat) :
    ∀ t ∈ pairEmitROBitsProg b d exit, b ≤ t.q ∧ t.q < b + pairEmitWidth d := by
  intro t ht
  unfold pairEmitROBitsProg at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht) | ht) | ht
  · have := skipNonesLProg_q_range b (d + 2) t ht; simp [pairEmitWidth]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [mT_q, pairEmitWidth]; try omega)
  · have := skipNonesRProg_q_range (b + 2 * (d + 2) + 6) (d + 1) t ht; simp [pairEmitWidth]; omega
  · have := wseqProg_q_range [some true, some true, some true, some false] (b + 2 * (d + 2) + 6 + 2 * (d + 1)) t ht
    simp [pairEmitWidth] at this ⊢; omega
  · simp only [List.mem_singleton] at ht; subst ht; simp [mT_q, pairEmitWidth]; omega
  · have := skipNonesRProg_q_range (b + 2 * (d + 2) + 6 + 2 * (d + 1) + 4 + 1) (d + 1) t ht
    simp [pairEmitWidth]; omega
  · have := wseqProg_q_range [some true, some true, some true, some true]
      (b + 2 * (d + 2) + 6 + 2 * (d + 1) + 4 + 1 + 2 * (d + 1)) t ht
    simp [pairEmitWidth] at this ⊢; omega
  · simp only [List.mem_singleton] at ht; subst ht; simp [mT_q, pairEmitWidth]; omega
  · have := skipNonesRProg_q_range
      (b + 2 * (d + 2) + 6 + 2 * (d + 1) + 4 + 1 + 2 * (d + 1) + 4 + 1) (d + 1) t ht
    simp [pairEmitWidth]; omega
  · simp only [List.mem_singleton] at ht; subst ht; simp [mT_q, pairEmitWidth]; omega

private theorem pairEmit_skipUnmarkedR {sub : Program} {lo hi s1 : Nat}
    (hlo : lo ≤ s1 + 1) (hhi : s1 + 2 < hi)
    (h1T : ∀ x y l r, firstMatch sub (wcfg (s1 + 1) x y l (some true) r) =
        some (mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none))
    (h2F : ∀ x y l r, firstMatch sub (wcfg (s1 + 2) x y l (some false) r) =
        some (mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none))
    (h2T : ∀ x y l r, firstMatch sub (wcfg (s1 + 2) x y l (some true) r) =
        some (mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none)) :
    ∀ (done : List Bool) (xt yt : Tape) (wl rest : List Sym) (r0 : Sym),
      RunsIn sub lo hi (2 * done.length)
        (wcfg (s1 + 1) xt yt wl (hd (encUnmarked done ++ r0 :: rest)) (encUnmarked done ++ r0 :: rest).tail)
        (wcfg (s1 + 1) xt yt ((encUnmarked done).reverse ++ wl) r0 rest) := by
  intro done
  induction done with
  | nil =>
      intro xt yt wl rest r0
      simpa [encUnmarked, hd] using RunsIn.zero (wcfg (s1 + 1) xt yt wl r0 rest)
  | cons b r ih =>
      intro xt yt wl rest r0
      have henc : encUnmarked (b :: r) = some true :: some b :: encUnmarked r := by
        simp [encUnmarked, List.flatMap_cons]
      have h1 := RunsIn.singleW (sub := sub) (lo := lo) (hi := hi) hlo (by omega)
        (h1T xt yt wl (some b :: encUnmarked r ++ r0 :: rest))
        (applyT_R (q := s1 + 1) (q' := s1 + 2) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
          wl (some b :: encUnmarked r ++ r0 :: rest))
      have h2 : RunsIn sub lo hi 1
          (wcfg (s1 + 2) xt yt (some true :: wl) (some b) (encUnmarked r ++ r0 :: rest))
          (wcfg (s1 + 1) xt yt (some b :: some true :: wl) (hd (encUnmarked r ++ r0 :: rest)) (encUnmarked r ++ r0 :: rest).tail) := by
        cases b
        · exact RunsIn.singleW (by omega) hhi (h2F xt yt (some true :: wl) _)
            (applyT_R (q := s1 + 2) (q' := s1 + 1) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt) _ _)
        · exact RunsIn.singleW (by omega) hhi (h2T xt yt (some true :: wl) _)
            (applyT_R (q := s1 + 2) (q' := s1 + 1) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt) _ _)
      have hrec := ih xt yt (some b :: some true :: wl) rest r0
      have htot := RunsIn.trans (RunsIn.trans h1 h2) hrec
      have hlen : 1 + 1 + 2 * r.length = 2 * (b :: r).length := by simp; omega
      rw [hlen] at htot
      exact RunsIn.cast (by simp [henc, hd, List.append_assoc])
        (by simp [henc, List.append_assoc]) htot

private theorem pairEmitROBitsProg_loop (b d exit : Nat) (front : List (List Sym)) (hfront : allNbL front)
    (hd_eq : front.length = d) (xt yt : Tape) (wlRest : List Sym) :
    ∀ (rem done : List Bool) (curOut wr : List Sym), nbL curOut → blL wr →
      ∃ steps wr', blL wr' ∧
        steps ≤ (rem.length + 1) * (4 * (curOut.length + 4 * rem.length + blocksLen front + 2 * (rem.length + done.length)) + 30) ∧
        RunsIn (pairEmitROBitsProg b d exit) b (b + pairEmitWidth d) steps
          (wcfg b xt yt
            (blocksWL (curOut :: front ++ [encUnmarked done ++ encMarked rem]) ++ wlRest) none wr)
          (wcfg exit xt yt
            (blocksWL ((curOut ++ encRO 0 (encBits rem)) :: front ++ [encUnmarked (done ++ rem)]) ++ wlRest) none wr') := by
  intro rem
  let sub := pairEmitROBitsProg b d exit
  let s1 := b + 2 * (d + 2)
  let sRF := s1 + 6
  let sWF := sRF + 2 * (d + 1)
  let sBackF := sWF + 4
  let sRT := sBackF + 1
  let sWT := sRT + 2 * (d + 1)
  let sBackT := sWT + 4
  let sREnd := sBackT + 1
  let sEnd := sREnd + 2 * (d + 1)
  have hmid_fm : ∀ (st : Nat) (c : Config) (tr : Trans),
      s1 ≤ st → st < s1 + 6 → c.q = st →
      firstMatch
        [ mT s1 (s1 + 1) none Move.R none,
          mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
          mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
          mT (s1 + 1) sREnd (some none) Move.N none,
          mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
          mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
          mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
          mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
          mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
          mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
          mT (s1 + 4) sRF (some none) Move.N none,
          mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
          mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
          mT (s1 + 5) sRT (some none) Move.N none ] c = some tr →
      firstMatch sub c = some tr := by
    intro st c tr hst1 hst2 hcq hfm
    unfold sub pairEmitROBitsProg
    dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd] at hfm ⊢
    simp only [List.append_assoc]
    refine Eq.trans (fm_skip (prog := skipNonesLProg b (d + 2)) ?_) (firstMatch_append_left hfm)
    intro u hu hq
    have := skipNonesLProg_q_range b (d + 2) u hu
    omega
  have h1T : ∀ x y l r, firstMatch sub (wcfg (s1 + 1) x y l (some true) r) =
      some (mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none) := by
    intro x y l r; apply hmid_fm (s1 + 1) _ _ (by omega) (by omega) rfl
    skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)]
  have h2F : ∀ x y l r, firstMatch sub (wcfg (s1 + 2) x y l (some false) r) =
      some (mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none) := by
    intro x y l r; apply hmid_fm (s1 + 2) _ _ (by omega) (by omega) rfl
    skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]
  have h2T : ∀ x y l r, firstMatch sub (wcfg (s1 + 2) x y l (some true) r) =
      some (mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none) := by
    intro x y l r; apply hmid_fm (s1 + 2) _ _ (by omega) (by omega) rfl
    skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)]
  induction rem with
  | nil =>
      intro done curOut wr hcurOut hwr
      let allBl := curOut :: front ++ [encUnmarked done ++ encMarked []]
      let topFront := curOut :: front
      have hall_len : allBl.length = d + 2 := by simp [allBl, hd_eq]
      have hall_nb : allNbL allBl :=
        allNbL_cons hcurOut (allNbL_append hfront (allNbL_cons (nbL_append (nbL_encUnmarked done) (nbL_encMarked [])) allNbL_nil))
      have htf_len : topFront.length = d + 1 := by simp [topFront, hd_eq]
      have htf_nb : allNbL topFront := allNbL_cons hcurOut hfront
      obtain ⟨stL, hleL, hL_raw⟩ := skipNonesLProg_run b allBl hall_nb xt yt wlRest wr
      have hL : RunsIn sub b (b + pairEmitWidth d) stL
          (wcfg b xt yt (blocksWL allBl ++ wlRest) none wr)
          (wcfg s1 xt yt wlRest none (encUnmarked done ++ none :: blocksWR topFront ++ wr)) := by
        have hm := RunsIn.embed (full := sub)
          (p1 := []) (sub := skipNonesLProg b (d + 2))
          (p2 := [ mT s1 (s1 + 1) none Move.R none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
            mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
            mT (s1 + 1) sREnd (some none) Move.N none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
            mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sRF (some none) Move.N none,
            mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
            mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 5) sRT (some none) Move.N none ] ++
            skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
            [mT sBackF b none Move.N none] ++
            skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
            [mT sBackT b none Move.N none] ++
            skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
          (lo := b) (hi := b + 2 * (d + 2)) (lo' := b) (hi' := b + pairEmitWidth d)
          (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.nil_append, List.append_assoc])
          (fun _ h => by simp at h) (by omega) (by simp [pairEmitWidth]; omega)
          (by simpa [hall_len] using hL_raw)
        exact RunsIn.cast rfl
          (by dsimp [s1]; simp [allBl, topFront, blocksWR, blocksWR_append, encMarked, List.append_assoc]) hm
      have hStep1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairEmitWidth d)
        (by omega) (by dsimp [s1, pairEmitWidth]; omega)
        (hmid_fm s1 _ _ (by omega) (by omega) rfl (by rw [firstMatch_pos _ _ _ (enT_any _ _)]))
        (applyT_R (q := s1) (q' := s1 + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          wlRest (encUnmarked done ++ none :: blocksWR topFront ++ wr))
      have hSkip := pairEmit_skipUnmarkedR (sub := sub) (lo := b) (hi := b + pairEmitWidth d) (s1 := s1)
        (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega) h1T h2F h2T
        done xt yt (none :: wlRest) (blocksWR topFront ++ wr) none
      have hHitNone := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairEmitWidth d)
        (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega)
        (hmid_fm (s1 + 1) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)]))
        (applyT_N (q := s1 + 1) (q' := sREnd) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          ((encUnmarked done).reverse ++ none :: wlRest) (blocksWR topFront ++ wr))
      obtain ⟨stR, hleR, hR_raw⟩ := skipNonesRProg_run sREnd topFront htf_nb xt yt
        ((encUnmarked done).reverse ++ none :: wlRest) wr
      have hR := RunsIn.embed (full := sub)
        (p1 := skipNonesLProg b (d + 2) ++
          [ mT s1 (s1 + 1) none Move.R none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
            mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
            mT (s1 + 1) sREnd (some none) Move.N none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
            mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sRF (some none) Move.N none,
            mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
            mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 5) sRT (some none) Move.N none ] ++
          skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
          [mT sBackF b none Move.N none] ++
          skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
          [mT sBackT b none Move.N none])
        (sub := skipNonesRProg sREnd (d + 1)) (p2 := [mT sEnd exit none Move.N none])
        (lo := sREnd) (hi := sREnd + 2 * (d + 1)) (lo' := b) (hi' := b + pairEmitWidth d)
        (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; try simp only [List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
          rcases hu with ((((((hu | hu) | hu) | hu) | hu) | hu) | hu) | hu
          · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (dsimp [mT_q, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; try omega)
          · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := wseqProg_q_range [some true, some true, some true, some false] sWF u hu
            dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
          · subst hu; dsimp [mT_q, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := skipNonesRProg_q_range sRT (d + 1) u hu; dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := wseqProg_q_range [some true, some true, some true, some true] sWT u hu
            dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
          · subst hu; dsimp [mT_q, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega)
        (by dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega)
        (by dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
        (by simpa [htf_len] using hR_raw)
      have hExit := RunsIn.embed (full := sub)
        (p1 := skipNonesLProg b (d + 2) ++
          [ mT s1 (s1 + 1) none Move.R none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
            mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
            mT (s1 + 1) sREnd (some none) Move.N none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
            mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sRF (some none) Move.N none,
            mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
            mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 5) sRT (some none) Move.N none ] ++
          skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
          [mT sBackF b none Move.N none] ++
          skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
          [mT sBackT b none Move.N none] ++
          skipNonesRProg sREnd (d + 1))
        (sub := [mT sEnd exit none Move.N none]) (p2 := [])
        (lo := sEnd) (hi := sEnd + 1) (lo' := b) (hi' := b + pairEmitWidth d)
        (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.append_nil, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
          rcases hu with (((((((hu | hu) | hu) | hu) | hu) | hu) | hu) | hu) | hu
          · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (dsimp [mT_q, sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; try omega)
          · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := wseqProg_q_range [some true, some true, some true, some false] sWF u hu
            dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
          · subst hu; dsimp [mT_q, sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := skipNonesRProg_q_range sRT (d + 1) u hu; dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := wseqProg_q_range [some true, some true, some true, some true] sWT u hu
            dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
          · subst hu; dsimp [mT_q, sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
          · have := skipNonesRProg_q_range sREnd (d + 1) u hu; dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega)
        (by dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega)
        (by dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
        (RunsIn.singleW (by omega) (by omega)
          (by rw [firstMatch_pos _ _ _ (enT_any _ _)])
          (applyT_N (q := sEnd) (q' := exit) (d := none) (c0 := none) (xt := xt) (yt := yt)
            (blocksWL topFront ++ (encUnmarked done).reverse ++ none :: wlRest) wr))
      have hs1 := RunsIn.trans hL hStep1
      have hs2 := RunsIn.trans_eq hs1 (by simp [List.append_assoc]) hSkip
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.append_assoc]) hHitNone
      have hs4 := RunsIn.trans_eq hs3 (by dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]) hR
      have hs5 := RunsIn.trans_eq hs4 (by dsimp [sEnd, sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; simp only [List.append_assoc]) hExit
      refine ⟨stL + 1 + 2 * done.length + 1 + stR + 1, wr, hwr, ?_, ?_⟩
      · have hall_len_sum : blocksLen allBl = curOut.length + 1 + blocksLen front + (2 * done.length + 1) := by
          simp [allBl, blocksLen_append, blocksLen, encUnmarked_len, encMarked_len]; omega
        have htf_len_sum : blocksLen topFront = curOut.length + 1 + blocksLen front := by
          simp [topFront, blocksLen]
        rw [hall_len_sum] at hleL
        rw [htf_len_sum] at hleR
        simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Nat.mul_zero]
        omega
      · exact RunsIn.cast
          (by simp [allBl, List.append_assoc])
          (by simp [topFront, blocksWL_append, blocksWL, encRO, repS_zero, encBits, List.flatMap_nil, List.append_assoc]) hs5
  | cons b_bit rem' ih =>
      intro done curOut wr hcurOut hwr
      let allBl := curOut :: front ++ [encUnmarked done ++ encMarked (b_bit :: rem')]
      let topFront := curOut :: front
      have hall_len : allBl.length = d + 2 := by simp [allBl, hd_eq]
      have hall_nb : allNbL allBl :=
        allNbL_cons hcurOut (allNbL_append hfront (allNbL_cons (nbL_append (nbL_encUnmarked done) (nbL_encMarked _)) allNbL_nil))
      have htf_len : topFront.length = d + 1 := by simp [topFront, hd_eq]
      have htf_nb : allNbL topFront := allNbL_cons hcurOut hfront
      have hSplit : encUnmarked done ++ encMarked (b_bit :: rem') =
          encUnmarked done ++ some false :: some b_bit :: encMarked rem' := by
        simp [encMarked, List.flatMap_cons]
      have hDone_snoc : some b_bit :: some true :: (encUnmarked done).reverse =
          (encUnmarked (done ++ [b_bit])).reverse := by
        simp [encUnmarked, List.flatMap_append, List.flatMap_cons]
      obtain ⟨stL, hleL, hL_raw⟩ := skipNonesLProg_run b allBl hall_nb xt yt wlRest wr
      have hL : RunsIn sub b (b + pairEmitWidth d) stL
          (wcfg b xt yt (blocksWL allBl ++ wlRest) none wr)
          (wcfg s1 xt yt wlRest none (encUnmarked done ++ some false :: some b_bit :: encMarked rem' ++ none :: blocksWR topFront ++ wr)) := by
        have hm := RunsIn.embed (full := sub)
          (p1 := []) (sub := skipNonesLProg b (d + 2))
          (p2 := [ mT s1 (s1 + 1) none Move.R none,
            mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
            mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
            mT (s1 + 1) sREnd (some none) Move.N none,
            mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
            mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
            mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
            mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
            mT (s1 + 4) sRF (some none) Move.N none,
            mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
            mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
            mT (s1 + 5) sRT (some none) Move.N none ] ++
            skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
            [mT sBackF b none Move.N none] ++
            skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
            [mT sBackT b none Move.N none] ++
            skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
          (lo := b) (hi := b + 2 * (d + 2)) (lo' := b) (hi' := b + pairEmitWidth d)
          (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.nil_append, List.append_assoc])
          (fun _ h => by simp at h) (by omega) (by simp [pairEmitWidth]; omega)
          (by simpa [hall_len] using hL_raw)
        exact RunsIn.cast rfl
          (by dsimp [s1]; simp [allBl, topFront, blocksWR, blocksWR_append, hSplit, List.append_assoc]) hm
      have hStep1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairEmitWidth d)
        (by omega) (by dsimp [s1, pairEmitWidth]; omega)
        (hmid_fm s1 _ _ (by omega) (by omega) rfl (by rw [firstMatch_pos _ _ _ (enT_any _ _)]))
        (applyT_R (q := s1) (q' := s1 + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          wlRest (encUnmarked done ++ some false :: some b_bit :: encMarked rem' ++ none :: blocksWR topFront ++ wr))
      have hSkip := pairEmit_skipUnmarkedR (sub := sub) (lo := b) (hi := b + pairEmitWidth d) (s1 := s1)
        (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega) h1T h2F h2T
        done xt yt (none :: wlRest) (some b_bit :: encMarked rem' ++ none :: blocksWR topFront ++ wr) (some false)
      have hFlip := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairEmitWidth d)
        (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega)
        (hmid_fm (s1 + 1) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_false _ _)]))
        (applyT_wR (q := s1 + 1) (q' := s1 + 3) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt)
          ((encUnmarked done).reverse ++ none :: wlRest) (some b_bit :: encMarked rem' ++ none :: blocksWR topFront ++ wr))
      let newOut := curOut ++ [some true, some true, some true, some b_bit]
      have hnewOut_nb : nbL newOut := nbL_append hcurOut (by simp [nbL])
      have hs1 := RunsIn.trans hL hStep1
      have hs2 := RunsIn.trans_eq hs1 (by simp [List.append_assoc]) hSkip
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.append_assoc]) hFlip
      have hMidBack : ∃ stM wr1, blL wr1 ∧
          stM ≤ 1 + ((encMarked rem').length + 1) + 2 * blocksLen topFront + 4 + 1 ∧
          RunsIn sub b (b + pairEmitWidth d) stM
            (wcfg (s1 + 3) xt yt (some true :: (encUnmarked done).reverse ++ none :: wlRest) (some b_bit)
              (encMarked rem' ++ none :: blocksWR topFront ++ wr))
            (wcfg b xt yt
              ([some b_bit, some true, some true, some true] ++ blocksWL topFront ++
                (encMarked rem').reverse ++ (encUnmarked (done ++ [b_bit])).reverse ++ none :: wlRest)
              none wr1) := by
        cases b_bit
        · have hBr := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairEmitWidth d)
            (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega)
            (hmid_fm (s1 + 3) _ _ (by omega) (by omega) rfl (by skip_ne; rw [firstMatch_pos _ _ _ (enT_false _ _)]))
            (applyT_R (q := s1 + 3) (q' := s1 + 4) (d := some (some false)) (c0 := some false) (xt := xt) (yt := yt)
              (some true :: (encUnmarked done).reverse ++ none :: wlRest)
              (encMarked rem' ++ none :: blocksWR topFront ++ wr))
          have hScan := scanR_toN_rule (sub := sub) (lo := b) (hi := b + pairEmitWidth d) (s := s1 + 4) (s_exit := sRF)
            (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega)
            (fun x y l r => hmid_fm (s1 + 4) _ _ (by omega) (by omega) rfl (by skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]))
            (fun x y l r => hmid_fm (s1 + 4) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)]))
            (fun x y l r => hmid_fm (s1 + 4) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)]))
            (encMarked rem') (nbL_encMarked rem') xt yt
            ((encUnmarked (done ++ [false])).reverse ++ none :: wlRest) (blocksWR topFront ++ wr)
          obtain ⟨stR, hleR, hR_raw⟩ := skipNonesRProg_run sRF topFront htf_nb xt yt
            ((encMarked rem').reverse ++ (encUnmarked (done ++ [false])).reverse ++ none :: wlRest) wr
          have hR := RunsIn.embed (full := sub)
            (p1 := skipNonesLProg b (d + 2) ++
              [ mT s1 (s1 + 1) none Move.R none,
                mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
                mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
                mT (s1 + 1) sREnd (some none) Move.N none,
                mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
                mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
                mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
                mT (s1 + 4) sRF (some none) Move.N none,
                mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
                mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 5) sRT (some none) Move.N none ])
            (sub := skipNonesRProg sRF (d + 1))
            (p2 := wseqProg [some true, some true, some true, some false] sWF ++
              [mT sBackF b none Move.N none] ++
              skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
              [mT sBackT b none Move.N none] ++
              skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
            (lo := sRF) (hi := sRF + 2 * (d + 1)) (lo' := b) (hi' := b + pairEmitWidth d)
            (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; try simp only [List.append_assoc])
            (fun u hu => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with hu | hu
              · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sRF, s1]; omega
              · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp [mT_q, sRF, s1]; try omega))
            (by dsimp [sRF, s1]; omega)
            (by dsimp [sRF, s1, pairEmitWidth]; omega)
            (by simpa [htf_len] using hR_raw)
          obtain ⟨wr1, hwr1_bl, hW_raw⟩ := run_wseq_in [some true, some true, some true, some false] sWF xt yt
            (blocksWL topFront ++ (encMarked rem').reverse ++ (encUnmarked (done ++ [false])).reverse ++ none :: wlRest)
            wr hwr
          have hW := RunsIn.embed (full := sub)
            (p1 := skipNonesLProg b (d + 2) ++
              [ mT s1 (s1 + 1) none Move.R none,
                mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
                mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
                mT (s1 + 1) sREnd (some none) Move.N none,
                mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
                mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
                mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
                mT (s1 + 4) sRF (some none) Move.N none,
                mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
                mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 5) sRT (some none) Move.N none ] ++
              skipNonesRProg sRF (d + 1))
            (sub := wseqProg [some true, some true, some true, some false] sWF)
            (p2 := [mT sBackF b none Move.N none] ++
              skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
              [mT sBackT b none Move.N none] ++
              skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
            (lo := sWF) (hi := sBackF) (lo' := b) (hi' := b + pairEmitWidth d)
            (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.append_assoc])
            (fun u hu => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with (hu | hu) | hu
              · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sWF, sRF, s1]; omega
              · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp [mT_q, sWF, sRF, s1]; try omega)
              · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sWF, sRF, s1]; omega)
            (by dsimp [sWF, sRF, s1]; omega)
            (by dsimp [sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
            (by simpa [sBackF, sWF] using hW_raw)
          have hBack := RunsIn.embed (full := sub)
            (p1 := skipNonesLProg b (d + 2) ++
              [ mT s1 (s1 + 1) none Move.R none,
                mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
                mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
                mT (s1 + 1) sREnd (some none) Move.N none,
                mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
                mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
                mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
                mT (s1 + 4) sRF (some none) Move.N none,
                mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
                mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 5) sRT (some none) Move.N none ] ++
              skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF)
            (sub := [mT sBackF b none Move.N none])
            (p2 := skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT ++
              [mT sBackT b none Move.N none] ++
              skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
            (lo := sBackF) (hi := sRT) (lo' := b) (hi' := b + pairEmitWidth d)
            (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.append_assoc])
            (fun u hu => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with ((hu | hu) | hu) | hu
              · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sBackF, sWF, sRF, s1]; omega
              · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp [mT_q, sBackF, sWF, sRF, s1]; try omega)
              · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sBackF, sWF, sRF, s1]; omega
              · have := wseqProg_q_range [some true, some true, some true, some false] sWF u hu
                dsimp [sBackF, sWF, sRF, s1] at this ⊢; omega)
            (by dsimp [sBackF, sWF, sRF, s1]; omega)
            (by dsimp [sRT, sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
            (RunsIn.singleW (by dsimp [sBackF, sWF, sRF, s1]; omega) (by dsimp [sRT, sBackF, sWF, sRF, s1]; omega)
              (by rw [firstMatch_pos _ _ _ (enT_any _ _)])
              (applyT_N (q := sBackF) (q' := b) (d := none) (c0 := none) (xt := xt) (yt := yt)
                ([some false, some true, some true, some true] ++ blocksWL topFront ++ (encMarked rem').reverse ++ (encUnmarked (done ++ [false])).reverse ++ none :: wlRest) wr1))
          have hm1 := RunsIn.trans_eq hBr (by simp [encUnmarked, List.flatMap_append, List.flatMap_cons, List.reverse_append, List.reverse_cons, hd, List.append_assoc]) hScan
          have hm2 := RunsIn.trans_eq hm1 (by dsimp [sRF, s1]; try simp only [List.append_assoc]; congr 1; try omega) hR
          have hm3 := RunsIn.trans_eq hm2 (by dsimp [sWF, sRF, s1]; try simp only [List.append_assoc]; congr 1; try omega) hW
          have hm4 := RunsIn.trans_eq hm3 (by dsimp [sBackF, sWF, sRF, s1]; simp [List.append_assoc]) hBack
          refine ⟨1 + ((encMarked rem').length + 1) + stR + 4 + 1, wr1, hwr1_bl, by omega, ?_⟩
          exact RunsIn.cast rfl (by simp [List.append_assoc]) hm4
        · have hBr := RunsIn.singleW (sub := sub) (lo := b) (hi := b + pairEmitWidth d)
            (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega)
            (hmid_fm (s1 + 3) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true _ _)]))
            (applyT_R (q := s1 + 3) (q' := s1 + 5) (d := some (some true)) (c0 := some true) (xt := xt) (yt := yt)
              (some true :: (encUnmarked done).reverse ++ none :: wlRest)
              (encMarked rem' ++ none :: blocksWR topFront ++ wr))
          have hScan := scanR_toN_rule (sub := sub) (lo := b) (hi := b + pairEmitWidth d) (s := s1 + 5) (s_exit := sRT)
            (by dsimp [s1]; omega) (by dsimp [s1, pairEmitWidth]; omega)
            (fun x y l r => hmid_fm (s1 + 5) _ _ (by omega) (by omega) rfl (by skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)]))
            (fun x y l r => hmid_fm (s1 + 5) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)]))
            (fun x y l r => hmid_fm (s1 + 5) _ _ (by omega) (by omega) rfl (by skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)]))
            (encMarked rem') (nbL_encMarked rem') xt yt
            ((encUnmarked (done ++ [true])).reverse ++ none :: wlRest) (blocksWR topFront ++ wr)
          obtain ⟨stR, hleR, hR_raw⟩ := skipNonesRProg_run sRT topFront htf_nb xt yt
            ((encMarked rem').reverse ++ (encUnmarked (done ++ [true])).reverse ++ none :: wlRest) wr
          have hR := RunsIn.embed (full := sub)
            (p1 := skipNonesLProg b (d + 2) ++
              [ mT s1 (s1 + 1) none Move.R none,
                mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
                mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
                mT (s1 + 1) sREnd (some none) Move.N none,
                mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
                mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
                mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
                mT (s1 + 4) sRF (some none) Move.N none,
                mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
                mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 5) sRT (some none) Move.N none ] ++
              skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
              [mT sBackF b none Move.N none])
            (sub := skipNonesRProg sRT (d + 1))
            (p2 := wseqProg [some true, some true, some true, some true] sWT ++
              [mT sBackT b none Move.N none] ++
              skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
            (lo := sRT) (hi := sRT + 2 * (d + 1)) (lo' := b) (hi' := b + pairEmitWidth d)
            (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; try simp only [List.append_assoc])
            (fun u hu => by
              simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
              rcases hu with (((hu | hu) | hu) | hu) | hu
              · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sRT, sBackF, sWF, sRF, s1]; omega
              · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp [mT_q, sRT, sBackF, sWF, sRF, s1]; try omega)
              · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sRT, sBackF, sWF, sRF, s1]; omega
              · have := wseqProg_q_range [some true, some true, some true, some false] sWF u hu
                dsimp [sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
              · subst hu; dsimp [mT_q, sRT, sBackF, sWF, sRF, s1]; omega)
            (by dsimp [sRT, sBackF, sWF, sRF, s1]; omega)
            (by dsimp [sRT, sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
            (by simpa [htf_len] using hR_raw)
          obtain ⟨wr1, hwr1_bl, hW_raw⟩ := run_wseq_in [some true, some true, some true, some true] sWT xt yt
            (blocksWL topFront ++ (encMarked rem').reverse ++ (encUnmarked (done ++ [true])).reverse ++ none :: wlRest)
            wr hwr
          have hW := RunsIn.embed (full := sub)
            (p1 := skipNonesLProg b (d + 2) ++
              [ mT s1 (s1 + 1) none Move.R none,
                mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
                mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
                mT (s1 + 1) sREnd (some none) Move.N none,
                mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
                mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
                mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
                mT (s1 + 4) sRF (some none) Move.N none,
                mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
                mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 5) sRT (some none) Move.N none ] ++
              skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
              [mT sBackF b none Move.N none] ++
              skipNonesRProg sRT (d + 1))
            (sub := wseqProg [some true, some true, some true, some true] sWT)
            (p2 := [mT sBackT b none Move.N none] ++
              skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
            (lo := sWT) (hi := sBackT) (lo' := b) (hi' := b + pairEmitWidth d)
            (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.append_assoc])
            (fun u hu => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with ((((hu | hu) | hu) | hu) | hu) | hu
              · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp [mT_q, sWT, sRT, sBackF, sWF, sRF, s1]; try omega)
              · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · have := wseqProg_q_range [some true, some true, some true, some false] sWF u hu
                dsimp [sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
              · subst hu; dsimp [mT_q, sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · have := skipNonesRProg_q_range sRT (d + 1) u hu; dsimp [sWT, sRT, sBackF, sWF, sRF, s1]; omega)
            (by dsimp [sWT, sRT, sBackF, sWF, sRF, s1]; omega)
            (by dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
            (by simpa [sBackT, sWT] using hW_raw)
          have hBack := RunsIn.embed (full := sub)
            (p1 := skipNonesLProg b (d + 2) ++
              [ mT s1 (s1 + 1) none Move.R none,
                mT (s1 + 1) (s1 + 2) (some (some true)) Move.R none,
                mT (s1 + 1) (s1 + 3) (some (some false)) Move.R (some (some true)),
                mT (s1 + 1) sREnd (some none) Move.N none,
                mT (s1 + 2) (s1 + 1) (some (some false)) Move.R none,
                mT (s1 + 2) (s1 + 1) (some (some true)) Move.R none,
                mT (s1 + 3) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 3) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some false)) Move.R none,
                mT (s1 + 4) (s1 + 4) (some (some true)) Move.R none,
                mT (s1 + 4) sRF (some none) Move.N none,
                mT (s1 + 5) (s1 + 5) (some (some false)) Move.R none,
                mT (s1 + 5) (s1 + 5) (some (some true)) Move.R none,
                mT (s1 + 5) sRT (some none) Move.N none ] ++
              skipNonesRProg sRF (d + 1) ++ wseqProg [some true, some true, some true, some false] sWF ++
              [mT sBackF b none Move.N none] ++
              skipNonesRProg sRT (d + 1) ++ wseqProg [some true, some true, some true, some true] sWT)
            (sub := [mT sBackT b none Move.N none])
            (p2 := skipNonesRProg sREnd (d + 1) ++ [mT sEnd exit none Move.N none])
            (lo := sBackT) (hi := sREnd) (lo' := b) (hi' := b + pairEmitWidth d)
            (by unfold sub pairEmitROBitsProg; dsimp only [s1, sRF, sWF, sBackF, sRT, sWT, sBackT, sREnd, sEnd]; simp only [List.append_assoc])
            (fun u hu => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with (((((hu | hu) | hu) | hu) | hu) | hu) | hu
              · have := skipNonesLProg_q_range b (d + 2) u hu; dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp [mT_q, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; try omega)
              · have := skipNonesRProg_q_range sRF (d + 1) u hu; dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · have := wseqProg_q_range [some true, some true, some true, some false] sWF u hu
                dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega
              · subst hu; dsimp [mT_q, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · have := skipNonesRProg_q_range sRT (d + 1) u hu; dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega
              · have := wseqProg_q_range [some true, some true, some true, some true] sWT u hu
                dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1] at this ⊢; omega)
            (by dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega)
            (by dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1, pairEmitWidth]; omega)
            (RunsIn.singleW (by dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega) (by dsimp [sREnd, sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; omega)
              (by rw [firstMatch_pos _ _ _ (enT_any _ _)])
              (applyT_N (q := sBackT) (q' := b) (d := none) (c0 := none) (xt := xt) (yt := yt)
                ([some true, some true, some true, some true] ++ blocksWL topFront ++ (encMarked rem').reverse ++ (encUnmarked (done ++ [true])).reverse ++ none :: wlRest) wr1))
          have hm1 := RunsIn.trans_eq hBr (by simp [encUnmarked, List.flatMap_append, List.flatMap_cons, List.reverse_append, List.reverse_cons, hd, List.append_assoc]) hScan
          have hm2 := RunsIn.trans_eq hm1 (by dsimp [sRT, sBackF, sWF, sRF, s1]; try simp only [List.append_assoc]; congr 1; try omega) hR
          have hm3 := RunsIn.trans_eq hm2 (by dsimp [sWT, sRT, sBackF, sWF, sRF, s1]; try simp only [List.append_assoc]; congr 1; try omega) hW
          have hm4 := RunsIn.trans_eq hm3 (by dsimp [sBackT, sWT, sRT, sBackF, sWF, sRF, s1]; simp [List.append_assoc]) hBack
          refine ⟨1 + ((encMarked rem').length + 1) + stR + 4 + 1, wr1, hwr1_bl, by omega, ?_⟩
          exact RunsIn.cast rfl (by simp [List.append_assoc]) hm4
      obtain ⟨stM, wr1, hwr1_bl, hleM, hM⟩ := hMidBack
      have hRound : RunsIn sub b (b + pairEmitWidth d) (stL + 1 + 2 * done.length + 1 + stM)
          (wcfg b xt yt (blocksWL allBl ++ wlRest) none wr)
          (wcfg b xt yt (blocksWL (newOut :: front ++ [encUnmarked (done ++ [b_bit]) ++ encMarked rem']) ++ wlRest) none wr1) := by
        have htot_step := RunsIn.trans hs3 hM
        exact RunsIn.cast rfl (by simp [topFront, newOut, blocksWL_append, blocksWL, List.append_assoc]) htot_step
      obtain ⟨st_rec, wr', hwr'_bl, hle_rec, hrec⟩ := ih (done ++ [b_bit]) newOut wr1 hnewOut_nb hwr1_bl
      have htot := RunsIn.trans hRound hrec
      refine ⟨(stL + 1 + 2 * done.length + 1 + stM) + st_rec, wr', hwr'_bl, ?_, ?_⟩
      · let B := 4 * (curOut.length + 4 * (b_bit :: rem').length + blocksLen front + 2 * ((b_bit :: rem').length + done.length)) + 30
        have hB_eq : 4 * (newOut.length + 4 * rem'.length + blocksLen front + 2 * (rem'.length + (done ++ [b_bit]).length)) + 30 = B := by
          simp only [B, newOut, List.length_append, List.length_cons, List.length_nil]; omega
        rw [hB_eq] at hle_rec
        have hmul : ((b_bit :: rem').length + 1) * B = B + (rem'.length + 1) * B := by
          simp only [List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
        have hall_len_sum : blocksLen allBl = curOut.length + 1 + blocksLen front + (2 * (b_bit :: rem').length + 2 * done.length + 1) := by
          simp [allBl, blocksLen_append, blocksLen, encUnmarked_len, encMarked_len]; omega
        have htf_len_sum : blocksLen topFront = curOut.length + 1 + blocksLen front := by
          simp [topFront, blocksLen]
        have hle_step : stL + 1 + 2 * done.length + 1 + stM ≤ B := by
          dsimp only [B]
          rw [hall_len_sum] at hleL
          rw [htf_len_sum] at hleM
          simp only [encMarked_len, List.length_cons] at hleL hleM ⊢
          omega
        exact Nat.le_trans (Nat.add_le_add hle_step hle_rec) (by rw [hmul]; exact Nat.le_refl _)
      · exact RunsIn.cast
          (by simp [allBl, List.append_assoc])
          (by simp [newOut, encRO_zero_encBits_cons, encUnmarked_append, List.append_assoc]) htot

theorem pairEmitROBitsProg_run (b d exit : Nat) (out : List Sym) (hout : nbL out)
    (front : List (List Sym)) (hfront : allNbL front) (hd_eq : front.length = d)
    (bs : List Bool) (xt yt : Tape) (wlRest wr : List Sym) (hwr : blL wr) :
    ∃ steps wr', blL wr' ∧
      steps ≤ (bs.length + 1) * (4 * (out.length + 4 * bs.length + blocksLen front + 2 * bs.length) + 30) ∧
      RunsIn (pairEmitROBitsProg b d exit) b (b + pairEmitWidth d) steps
        (wcfg b xt yt (blocksWL (out :: front ++ [encMarked bs]) ++ wlRest) none wr)
        (wcfg exit xt yt (blocksWL ((out ++ encRO 0 (encBits bs)) :: front ++ [encUnmarked bs]) ++ wlRest) none wr') := by
  obtain ⟨st, wr', hwr'_bl, hle, hrun⟩ :=
    pairEmitROBitsProg_loop b d exit front hfront hd_eq xt yt wlRest bs [] out wr hout hwr
  refine ⟨st, wr', hwr'_bl, by simpa using hle, ?_⟩
  exact RunsIn.cast
    (by simp [encUnmarked, List.append_assoc])
    (by simp [List.append_assoc]) hrun

-- ── 4E. 一進位 M 個 false 之 RO 輸出器 `unaryEmitROFalseProg` ─────────────────

def unaryEmitROFalseProg (b exit : Nat) : Program :=
  [ mT b (b + 1) none Move.L none,
    mT (b + 1) (b + 1) (some (some false)) Move.L none,
    mT (b + 1) (b + 1) (some (some true)) Move.L none,
    mT (b + 1) (b + 2) (some none) Move.L none,
    mT (b + 2) (b + 2) (some (some true)) Move.L none,
    mT (b + 2) (b + 3) (some (some false)) Move.R (some (some true)),
    mT (b + 2) (b + 7) (some none) Move.R none,
    mT (b + 3) (b + 3) (some (some true)) Move.R none,
    mT (b + 3) (b + 4) (some none) Move.R none,
    mT (b + 4) (b + 4) (some (some false)) Move.R none,
    mT (b + 4) (b + 4) (some (some true)) Move.R none,
    mT (b + 4) (b + 5) (some none) Move.N none,
    mT (b + 5) (b + 6) none Move.R (some (some true)),
    mT (b + 6) b none Move.R (some (some false)),
    mT (b + 7) (b + 7) (some (some true)) Move.R none,
    mT (b + 7) (b + 8) (some none) Move.R none,
    mT (b + 8) (b + 8) (some (some false)) Move.R none,
    mT (b + 8) (b + 8) (some (some true)) Move.R none,
    mT (b + 8) exit (some none) Move.N none ]

theorem unaryEmitROFalseProg_q_range (b exit : Nat) :
    ∀ t ∈ unaryEmitROFalseProg b exit, b ≤ t.q ∧ t.q < b + 9 := by
  intro t ht
  simp only [unaryEmitROFalseProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [mT_q]; try omega)

private theorem unaryEmitROFalseProg_loop (b exit : Nat) (xt yt : Tape) (L : List Sym) :
    ∀ (rem done : Nat) (curOut wr : List Sym), nbL curOut → blL wr →
      ∃ steps wr', blL wr' ∧
        steps ≤ (rem + 1) * (4 * (curOut.length + 3 * rem + done) + 16) ∧
        RunsIn (unaryEmitROFalseProg b exit) b (b + 9) steps
          (wcfg b xt yt (curOut.reverse ++ none :: repS done (some true) ++ repS rem (some false) ++ none :: L) none wr)
          (wcfg exit xt yt ((curOut ++ encRO 0 (List.replicate rem false)).reverse ++ none :: repS (done + rem) (some true) ++ none :: L) none wr') := by
  intro rem
  let sub := unaryEmitROFalseProg b exit
  induction rem with
  | zero =>
      intro done curOut wr hcurOut hwr
      let tailB := repS done (some true) ++ none :: L
      have h0 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; rw [firstMatch_pos _ _ _ (enT_any _ _)])
        (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          (curOut.reverse ++ none :: tailB) wr)
      have h1 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 1) (s_exit := b + 2)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        curOut.reverse (nbL_reverse hcurOut) xt yt tailB (none :: wr)
      have h2a := sub_scanL_rep_eq true (sub := sub) (lo := b) (hi := b + 9) (s := b + 2)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt tailB.tail (none :: curOut ++ none :: wr)
        (hd tailB) none L (hd_cons_tail_append (repS done (some true)) none L)
      have h2b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_R (q := b + 2) (q' := b + 7) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          L (repS done (some true) ++ none :: curOut ++ none :: wr))
      have h7a := sub_scanR_rep_eq true (sub := sub) (lo := b) (hi := b + 9) (s := b + 7)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt (none :: L) (repS done (some true) ++ none :: curOut ++ none :: wr).tail
        (hd (repS done (some true) ++ none :: curOut ++ none :: wr)) none (curOut ++ none :: wr)
        (by simpa [List.append_assoc] using hd_cons_tail_append (repS done (some true)) none (curOut ++ none :: wr))
      have h7b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_R (q := b + 7) (q' := b + 8) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          (repS done (some true) ++ none :: L) (curOut ++ none :: wr))
      have h8 := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 8) (s_exit := exit)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        curOut hcurOut xt yt (none :: repS done (some true) ++ none :: L) wr
      have hs1 := RunsIn.trans_eq h0 (by simp [List.append_assoc]) h1
      have hs2 := RunsIn.trans_eq hs1 (by simp [List.reverse_reverse, List.append_assoc]) h2a
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.append_assoc]) h2b
      have hs4 := RunsIn.trans_eq hs3 (by simp [List.append_assoc]) h7a
      have hs5 := RunsIn.trans_eq hs4 (by simp [List.append_assoc]) h7b
      have hs6 := RunsIn.trans_eq hs5 (by simp [repS_reverse, List.append_assoc]) h8
      refine ⟨1 + (curOut.reverse.length + 1) + done + 1 + done + 1 + (curOut.length + 1), wr, hwr, ?_, ?_⟩
      · simp only [List.length_reverse]; omega
      · exact RunsIn.cast
          (by simp [tailB, repS_zero, List.append_assoc])
          (by simp [encRO, repS_zero, List.append_assoc]) hs6
  | succ rem ih =>
      intro done curOut wr hcurOut hwr
      let tailB := repS done (some true) ++ some false :: repS rem (some false) ++ none :: L
      have h0 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; rw [firstMatch_pos _ _ _ (enT_any _ _)])
        (applyT_L (q := b) (q' := b + 1) (d := none) (c0 := none) (xt := xt) (yt := yt)
          (curOut.reverse ++ none :: tailB) wr)
      have h1 := scanL_at_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 1) (s_exit := b + 2)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        curOut.reverse (nbL_reverse hcurOut) xt yt tailB (none :: wr)
      have h2a := sub_scanL_rep_eq true (sub := sub) (lo := b) (hi := b + 9) (s := b + 2)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt tailB.tail (none :: curOut ++ none :: wr)
        (hd tailB) (some false) (repS rem (some false) ++ none :: L)
        (by simpa [tailB, List.append_assoc] using hd_cons_tail_append (repS done (some true)) (some false) (repS rem (some false) ++ none :: L))
      have h2b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_false _ _)])
        (applyT_wR (q := b + 2) (q' := b + 3) (d := some (some false)) (b := some true) (c0 := some false) (xt := xt) (yt := yt)
          (repS rem (some false) ++ none :: L) (repS done (some true) ++ none :: curOut ++ none :: wr))
      have h3a := sub_scanR_rep_eq true (sub := sub) (lo := b) (hi := b + 9) (s := b + 3)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_true l r)])
        done xt yt (some true :: repS rem (some false) ++ none :: L)
        (repS done (some true) ++ none :: curOut ++ none :: wr).tail
        (hd (repS done (some true) ++ none :: curOut ++ none :: wr))
        none (curOut ++ none :: wr)
        (by simpa [List.append_assoc] using hd_cons_tail_append (repS done (some true)) none (curOut ++ none :: wr))
      have h3b := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok _ _)])
        (applyT_R (q := b + 3) (q' := b + 4) (d := some none) (c0 := none) (xt := xt) (yt := yt)
          (repS done (some true) ++ some true :: repS rem (some false) ++ none :: L) (curOut ++ none :: wr))
      have h4 := scanR_toN_rule (sub := sub) (lo := b) (hi := b + 9) (s := b + 4) (s_exit := b + 5)
        (by omega) (by omega)
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_false l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; rw [firstMatch_pos _ _ _ (enT_true l r)])
        (fun x y l r => by unfold sub unaryEmitROFalseProg; skip_ne; fm_neq; fm_neq; rw [firstMatch_pos _ _ _ (enT_none_ok l r)])
        curOut hcurOut xt yt (none :: repS done (some true) ++ some true :: repS rem (some false) ++ none :: L) wr
      have h5 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
        (applyT_wR_bl (q := b + 5) (q' := b + 6) (d := none) (b := some true) (c0 := none) (xt := xt) (yt := yt)
          (curOut.reverse ++ none :: repS done (some true) ++ some true :: repS rem (some false) ++ none :: L) wr hwr)
      have h6 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 9) (by omega) (by omega)
        (by unfold sub unaryEmitROFalseProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
        (applyT_wR_bl (q := b + 6) (q' := b) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
          (some true :: curOut.reverse ++ none :: repS done (some true) ++ some true :: repS rem (some false) ++ none :: L) wr.tail (blL_tail hwr))
      have hs1 := RunsIn.trans_eq h0 (by simp [List.append_assoc]) h1
      have hs2 := RunsIn.trans_eq hs1 (by simp [List.reverse_reverse, List.append_assoc]) h2a
      have hs3 := RunsIn.trans_eq hs2 (by simp [List.append_assoc]) h2b
      have hs4 := RunsIn.trans_eq hs3 (by simp [List.append_assoc]) h3a
      have hs5 := RunsIn.trans_eq hs4 (by simp [List.append_assoc]) h3b
      have hs6 := RunsIn.trans_eq hs5 (by simp [repS_reverse, List.append_assoc]) h4
      have hs7 := RunsIn.trans_eq hs6 (by simp [List.append_assoc]) h5
      have hs8 := RunsIn.trans_eq hs7 (by simp [List.append_assoc]) h6
      let newOut := curOut ++ [some true, some false]
      have hnewOut_nb : nbL newOut := nbL_append hcurOut (by simp [nbL])
      obtain ⟨st_rec, wr', hwr'_bl, hle_rec, hrec⟩ := ih (done + 1) newOut wr.tail.tail hnewOut_nb (blL_tail (blL_tail hwr))
      have hstep_cast : RunsIn sub b (b + 9) _
          (wcfg b xt yt (curOut.reverse ++ none :: repS done (some true) ++ repS (rem + 1) (some false) ++ none :: L) none wr)
          (wcfg b xt yt (newOut.reverse ++ none :: repS (done + 1) (some true) ++ repS rem (some false) ++ none :: L) none wr.tail.tail) :=
        RunsIn.cast
          (by simp [tailB, repS_succ, List.append_assoc])
          (by simp [newOut, repS_reverse, repS_succ, repS_cons_mid, List.append_assoc]) hs8
      have htot := RunsIn.trans hstep_cast hrec
      refine ⟨(1 + (curOut.reverse.length + 1) + done + 1 + done + 1 + (curOut.length + 1) + 1 + 1) + st_rec, wr', hwr'_bl, ?_, ?_⟩
      · let B := 4 * (curOut.length + 3 * (rem + 1) + done) + 16
        have hB_eq : 4 * (newOut.length + 3 * rem + (done + 1)) + 16 = B := by
          have hnew_len : newOut.length = curOut.length + 2 := by simp [newOut]
          rw [hnew_len]; dsimp only [B]; omega
        rw [hB_eq] at hle_rec
        have hmul : (rem + 1 + 1) * B = B + (rem + 1) * B := by rw [Nat.succ_mul, Nat.add_comm]
        have hle_step : 1 + (curOut.reverse.length + 1) + done + 1 + done + 1 + (curOut.length + 1) + 1 + 1 ≤ B := by
          dsimp only [B]; simp only [List.length_reverse]; omega
        exact Nat.le_trans (Nat.add_le_add hle_step hle_rec) (by rw [hmul]; exact Nat.le_refl _)
      · exact RunsIn.cast rfl
          (by
            have hrep : List.replicate (rem + 1) false = false :: List.replicate rem false := rfl
            simp only [newOut, encRO, repS_zero, hrep, List.flatMap_cons, List.append_assoc]
            rw [show done + 1 + rem = done + (rem + 1) by omega]
            simp [repS_zero, List.append_assoc]) htot

theorem unaryEmitROFalseProg_run (b exit : Nat) (out : List Sym) (hout : nbL out)
    (M : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ steps wr', blL wr' ∧
      steps ≤ (M + 1) * (4 * (out.length + 3 * M) + 16) ∧
      RunsIn (unaryEmitROFalseProg b exit) b (b + 9) steps
        (wcfg b xt yt (out.reverse ++ none :: repS M (some false) ++ none :: L) none wr)
        (wcfg exit xt yt ((out ++ encRO 0 (List.replicate M false)).reverse ++ none :: repS M (some true) ++ none :: L) none wr') := by
  obtain ⟨st, wr', hwr'_bl, hle, hrun⟩ := unaryEmitROFalseProg_loop b exit xt yt L M 0 out wr hout hwr
  refine ⟨st, wr', hwr'_bl, by simpa using hle, ?_⟩
  exact RunsIn.cast (by simp [repS_zero]) (by simp [Nat.zero_add]) hrun

-- ── 4F. 多項式一進位建構器 `polyBuildProg` ──────────────────────────────────

def powStepProg (b : Nat) : Program :=
  copy2ndProg b (b + 11) ++ mulProg (b + 11)

theorem powStepProg_q_range (b : Nat) : ∀ t ∈ powStepProg b, b ≤ t.q ∧ t.q < b + 29 := by
  intro t ht
  simp only [powStepProg, List.mem_append] at ht
  rcases ht with h | h
  · have := copy2ndProg_q_range b (b + 11) t h; omega
  · have := mulProg_q_range (b + 11) t h; omega

def powStepBound (P N : Nat) : Nat :=
  (N + 1) * (4 * N + 2 * P + 12) + 1 +
    (1 + (P + 1) * (2 * P * N + 2 * N + 2 * P + 7 + (N + 1) * (2 * P * N + 4 * N + 5)))

theorem powStepProg_run (b P N : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ steps wr', blL wr' ∧
      steps ≤ powStepBound P N ∧
      RunsIn (powStepProg b) b (b + 29) steps
        (wcfg b xt yt (repS P (some false) ++ none :: repS N (some false) ++ none :: L) none wr)
        (wcfg (b + 29) xt yt
          (repS (P * N) (some false) ++ none :: repS N (some false) ++ none ::
            repS P (some true) ++ none :: repS N (some false) ++ none :: L) none wr') := by
  obtain ⟨st1, wr1, hwr1_bl, hle1, h1_raw⟩ :=
    copy2ndProg_run b (b + 11) (repS P (some false)) (nbL_repS (by simp)) N xt yt L wr hwr
  have h1 := RunsIn.embed (full := powStepProg b)
    (p1 := []) (sub := copy2ndProg b (b + 11)) (p2 := mulProg (b + 11))
    (lo := b) (hi := b + 11) (lo' := b) (hi' := b + 29)
    (by simp [powStepProg]) (fun _ h => by simp at h) (by omega) (by omega) h1_raw
  obtain ⟨wr', hwr'_bl, h2_raw⟩ :=
    mulProg_run (b + 11) P N xt yt (repS N (some false) ++ none :: L) wr1 hwr1_bl
  have h2 := RunsIn.embed (full := powStepProg b)
    (p1 := copy2ndProg b (b + 11)) (sub := mulProg (b + 11)) (p2 := [])
    (lo := b + 11) (hi := b + 29) (lo' := b) (hi' := b + 29)
    (by simp [powStepProg])
    (fun u hu => (copy2ndProg_q_range b (b + 11) u hu).2) (by omega) (by omega)
    (by simpa [Nat.add_assoc] using h2_raw)
  have htot := RunsIn.trans_eq h1 (by simp [repS_reverse, List.append_assoc]) h2
  have hle2 := mulSteps_le P N
  refine ⟨st1 + mulSteps P N, wr', hwr'_bl, ?_, ?_⟩
  · dsimp only [powStepBound]; simp only [repS_length] at hle1; omega
  · exact RunsIn.cast (by simp [repS_reverse]) (by simp [List.append_assoc]) htot

def powLoopProg (b : Nat) : Nat → Program
  | 0 => []
  | j + 1 => powLoopProg b j ++ powStepProg (b + 29 * j)

theorem powLoopProg_q_range (b j : Nat) :
    ∀ t ∈ powLoopProg b j, b ≤ t.q ∧ t.q < b + 29 * j := by
  induction j with
  | zero => intro t ht; simp [powLoopProg] at ht
  | succ j ih =>
      intro t ht
      simp only [powLoopProg, List.mem_append] at ht
      rcases ht with ht | ht
      · have := ih t ht; omega
      · have := powStepProg_q_range (b + 29 * j) t ht; omega

def powGarbBound : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, N => N ^ j + N + 2 + powGarbBound j N

def powLoopBound : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, N => powLoopBound j N + powStepBound (N ^ j) N

theorem poly_powStepBound_of_poly {f : Nat → Nat} (hf : Poly f) :
    Poly (fun n => powStepBound (f n) n) := by
  unfold powStepBound
  have h1 : Poly (fun n => (n + 1) * (4 * n + 2 * f n + 12) + 1) :=
    poly_add_const (poly_mul (poly_add_const poly_id 1)
      (poly_add_const (poly_add (poly_const_mul 4 poly_id) (poly_const_mul 2 hf)) 12)) 1
  have hfn : Poly (fun n => 2 * (f n * n)) := poly_const_mul 2 (poly_mul hf poly_id)
  have hinner : Poly (fun n => 2 * f n * n + 2 * n + 2 * f n + 7 + (n + 1) * (2 * f n * n + 4 * n + 5)) := by
    have hmul_eq (n : Nat) : 2 * f n * n = 2 * (f n * n) := Nat.mul_assoc _ _ _
    have ha : Poly (fun n => 2 * f n * n + 2 * n + 2 * f n + 7) := by
      simpa [hmul_eq] using poly_add_const (poly_add (poly_add hfn (poly_const_mul 2 poly_id)) (poly_const_mul 2 hf)) 7
    have hb : Poly (fun n => (n + 1) * (2 * f n * n + 4 * n + 5)) := by
      simpa [hmul_eq] using poly_mul (poly_add_const poly_id 1)
        (poly_add_const (poly_add hfn (poly_const_mul 4 poly_id)) 5)
    exact poly_add ha hb
  have h2 : Poly (fun n => 1 + (f n + 1) * (2 * f n * n + 2 * n + 2 * f n + 7 + (n + 1) * (2 * f n * n + 4 * n + 5))) := by
    have hadd := poly_add (poly_const 1) (poly_mul (poly_add_const hf 1) hinner)
    simpa [Nat.add_comm] using hadd
  exact poly_add h1 h2

theorem poly_powGarbBound (j : Nat) : Poly (powGarbBound j) := by
  induction j with
  | zero => exact poly_const 0
  | succ j ih =>
      have hfn : powGarbBound (j + 1) = fun N => N ^ j + N + 2 + powGarbBound j N := rfl
      rw [hfn]
      exact poly_add (poly_add_const (poly_add (poly_pow_const j) poly_id) 2) ih

theorem poly_powLoopBound (j : Nat) : Poly (powLoopBound j) := by
  induction j with
  | zero => exact poly_const 0
  | succ j ih =>
      have hfn : powLoopBound (j + 1) = fun N => powLoopBound j N + powStepBound (N ^ j) N := rfl
      rw [hfn]
      exact poly_add ih (poly_powStepBound_of_poly (poly_pow_const j))

theorem powLoopProg_run (b j N : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ steps garb wr', allNbL garb ∧ garb.length = 2 * j ∧ blocksLen garb ≤ powGarbBound j N ∧
      steps ≤ powLoopBound j N ∧ blL wr' ∧
      RunsIn (powLoopProg b j) b (b + 29 * j) steps
        (wcfg b xt yt (repS 1 (some false) ++ none :: repS N (some false) ++ none :: L) none wr)
        (wcfg (b + 29 * j) xt yt (repS (N ^ j) (some false) ++ none :: repS N (some false) ++ none :: blocksWL garb ++ L) none wr') := by
  induction j with
  | zero =>
      refine ⟨0, [], wr, allNbL_nil, rfl, by simp [powGarbBound, blocksLen], by simp [powLoopBound], hwr, ?_⟩
      simpa [powLoopProg, blocksWL] using RunsIn.zero (wcfg b xt yt (repS 1 (some false) ++ none :: repS N (some false) ++ none :: L) none wr)
  | succ j ih =>
      obtain ⟨st1, garb1, wr1, hnb1, hlen1, hg1, hs1_le, hwr1_bl, h1_raw⟩ := ih
      have h1 := RunsIn.embed (full := powLoopProg b (j + 1))
        (p1 := []) (sub := powLoopProg b j) (p2 := powStepProg (b + 29 * j))
        (lo := b) (hi := b + 29 * j) (lo' := b) (hi' := b + 29 * (j + 1))
        (by simp [powLoopProg]) (fun _ h => by simp at h) (by omega) (by omega) h1_raw
      obtain ⟨st2, wr', hwr'_bl, hs2_le, h2_raw⟩ :=
        powStepProg_run (b + 29 * j) (N ^ j) N xt yt (blocksWL garb1 ++ L) wr1 hwr1_bl
      have h2 := RunsIn.embed (full := powLoopProg b (j + 1))
        (p1 := powLoopProg b j) (sub := powStepProg (b + 29 * j)) (p2 := [])
        (lo := b + 29 * j) (hi := b + 29 * j + 29) (lo' := b) (hi' := b + 29 * (j + 1))
        (by simp [powLoopProg])
        (fun u hu => (powLoopProg_q_range b j u hu).2) (by omega) (by omega) h2_raw
      have htot := RunsIn.trans_eq h1 (by simp [List.append_assoc]) h2
      let garb := [repS (N ^ j) (some true), repS N (some false)] ++ garb1
      have hnb : allNbL garb :=
        allNbL_cons (nbL_repS (by simp)) (allNbL_cons (nbL_repS (by simp)) hnb1)
      refine ⟨st1 + st2, garb, wr', hnb, by simp [garb, hlen1]; omega, ?_, ?_, hwr'_bl, ?_⟩
      · simp [garb, blocksLen, repS_length, powGarbBound]; omega
      · simp [powLoopBound]; omega
      · exact RunsIn.cast rfl
          (by
            have hq : b + 29 * j + 29 = b + 29 * (j + 1) := by omega
            rw [hq]
            simp [garb, blocksWL, repS_reverse, Nat.pow_succ, List.append_assoc]) htot

def polyBuildWidth (c k : Nat) : Nat := 29 * k + 2 * c + 21

def polyBuildProg (b c k : Nat) : Program :=
  let b1 := b + 2
  let b2 := b1 + 29 * k
  let b3 := b2 + (c + 1)
  let b4 := b3 + 18
  wseqProg [none, some false] b ++
  powLoopProg b1 k ++
  wseqProg (none :: repS c (some false)) b2 ++
  mulProg b3 ++
  wseqProg (repS c (some false)) b4

theorem polyBuildProg_q_range (b c k : Nat) :
    ∀ t ∈ polyBuildProg b c k, b ≤ t.q ∧ t.q < b + polyBuildWidth c k := by
  intro t ht
  unfold polyBuildProg at ht
  simp only [List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · have := wseqProg_q_range [none, some false] b t ht; simp [polyBuildWidth] at this ⊢; omega
  · have := powLoopProg_q_range (b + 2) k t ht; simp [polyBuildWidth]; omega
  · have := wseqProg_q_range (none :: repS c (some false)) (b + 2 + 29 * k) t ht
    simp [polyBuildWidth, repS_length] at this ⊢; omega
  · have := mulProg_q_range (b + 2 + 29 * k + (c + 1)) t ht; simp [polyBuildWidth]; omega
  · have := wseqProg_q_range (repS c (some false)) (b + 2 + 29 * k + (c + 1) + 18) t ht
    simp [polyBuildWidth, repS_length] at this ⊢; omega

def polyMidBound (c k N : Nat) : Nat := c + N ^ k + N + 3 + powGarbBound k N

def polyBuildBound (c k N : Nat) : Nat :=
  2 + powLoopBound k N + (c + 1) +
    (1 + (N ^ k + 1) * (2 * N ^ k * c + 2 * c + 2 * N ^ k + 7 + (c + 1) * (2 * N ^ k * c + 4 * c + 5))) + c

theorem poly_polyMidBound (c k : Nat) : Poly (polyMidBound c k) := by
  unfold polyMidBound
  exact poly_add (poly_add_const (poly_add (poly_add (poly_const c) (poly_pow_const k)) poly_id) 3) (poly_powGarbBound k)

theorem poly_polyBuildBound (c k : Nat) : Poly (polyBuildBound c k) := by
  unfold polyBuildBound
  have h1 : Poly (fun n => 2 + powLoopBound k n + (c + 1)) :=
    poly_add_const (poly_add (poly_const 2) (poly_powLoopBound k)) (c + 1)
  have hmul : Poly (fun n => 2 * n ^ k * c) := by
    have heq : (fun n => 2 * n ^ k * c) = (fun n => (2 * c) * n ^ k) := by
      funext n; rw [Nat.mul_assoc, Nat.mul_comm (n ^ k) c, ← Nat.mul_assoc]
    rw [heq]; exact poly_const_mul (2 * c) (poly_pow_const k)
  have hinner : Poly (fun n => 2 * n ^ k * c + 2 * c + 2 * n ^ k + 7 + (c + 1) * (2 * n ^ k * c + 4 * c + 5)) :=
    poly_add
      (poly_add_const (poly_add (poly_add_const hmul (2 * c)) (poly_const_mul 2 (poly_pow_const k))) 7)
      (poly_const_mul (c + 1) (poly_add_const (poly_add_const hmul (4 * c)) 5))
  have h2 : Poly (fun n => 1 + (n ^ k + 1) * (2 * n ^ k * c + 2 * c + 2 * n ^ k + 7 + (c + 1) * (2 * n ^ k * c + 4 * c + 5))) :=
    poly_add (poly_const 1) (poly_mul (poly_add_const (poly_pow_const k) 1) hinner)
  exact poly_add_const (poly_add h1 h2) c

theorem polyBuildProg_run (b c k N : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ steps mid wr', allNbL mid ∧ mid.length = 2 * k + 3 ∧ blocksLen mid ≤ polyMidBound c k N ∧
      steps ≤ polyBuildBound c k N ∧ blL wr' ∧
      RunsIn (polyBuildProg b c k) b (b + polyBuildWidth c k) steps
        (wcfg b xt yt (repS N (some false) ++ none :: L) none wr)
        (wcfg (b + polyBuildWidth c k) xt yt (blocksWL (repS (polyB c k N) (some false) :: mid) ++ L) none wr') := by
  let sub := polyBuildProg b c k
  let b1 := b + 2
  let b2 := b1 + 29 * k
  let b3 := b2 + (c + 1)
  let b4 := b3 + 18
  obtain ⟨wr1, hwr1_bl, hW1_raw⟩ := run_wseq_in [none, some false] b xt yt (repS N (some false) ++ none :: L) wr hwr
  have hW1 := RunsIn.embed (full := sub)
    (p1 := []) (sub := wseqProg [none, some false] b)
    (p2 := powLoopProg b1 k ++ wseqProg (none :: repS c (some false)) b2 ++ mulProg b3 ++ wseqProg (repS c (some false)) b4)
    (lo := b) (hi := b1) (lo' := b) (hi' := b + polyBuildWidth c k)
    (by unfold sub polyBuildProg; dsimp only [b1, b2, b3, b4]; simp only [List.nil_append, List.append_assoc])
    (fun _ h => by simp at h) (by omega) (by dsimp [b1, polyBuildWidth]; omega)
    (by simpa [b1] using hW1_raw)
  obtain ⟨stL, garb, wr2, hgarb_nb, hgarb_len, hg_le, hl_le, hwr2_bl, hL_raw⟩ :=
    powLoopProg_run b1 k N xt yt L wr1 hwr1_bl
  have hL := RunsIn.embed (full := sub)
    (p1 := wseqProg [none, some false] b) (sub := powLoopProg b1 k)
    (p2 := wseqProg (none :: repS c (some false)) b2 ++ mulProg b3 ++ wseqProg (repS c (some false)) b4)
    (lo := b1) (hi := b2) (lo' := b) (hi' := b + polyBuildWidth c k)
    (by unfold sub polyBuildProg; dsimp only [b1, b2, b3, b4]; simp only [List.append_assoc])
    (fun u hu => by have := wseqProg_q_range [none, some false] b u hu; dsimp [b1] at this ⊢; omega)
    (by dsimp [b1]; omega) (by dsimp [b2, b1, polyBuildWidth]; omega) hL_raw
  obtain ⟨wr3, hwr3_bl, hW2_raw⟩ := run_wseq_in (none :: repS c (some false)) b2 xt yt
    (repS (N ^ k) (some false) ++ none :: repS N (some false) ++ none :: blocksWL garb ++ L) wr2 hwr2_bl
  have hW2 := RunsIn.embed (full := sub)
    (p1 := wseqProg [none, some false] b ++ powLoopProg b1 k) (sub := wseqProg (none :: repS c (some false)) b2)
    (p2 := mulProg b3 ++ wseqProg (repS c (some false)) b4)
    (lo := b2) (hi := b3) (lo' := b) (hi' := b + polyBuildWidth c k)
    (by unfold sub polyBuildProg; dsimp only [b1, b2, b3, b4]; simp only [List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with hu | hu
      · have := wseqProg_q_range [none, some false] b u hu; dsimp [b2, b1] at this ⊢; omega
      · have := powLoopProg_q_range b1 k u hu; dsimp [b2, b1]; omega)
    (by dsimp [b2, b1]; omega) (by dsimp [b3, b2, b1, polyBuildWidth]; omega)
    (by simpa [b3, repS_length] using hW2_raw)
  obtain ⟨wr4, hwr4_bl, hM_raw⟩ := mulProg_run b3 (N ^ k) c xt yt
    (repS N (some false) ++ none :: blocksWL garb ++ L) wr3 hwr3_bl
  have hM := RunsIn.embed (full := sub)
    (p1 := wseqProg [none, some false] b ++ powLoopProg b1 k ++ wseqProg (none :: repS c (some false)) b2)
    (sub := mulProg b3) (p2 := wseqProg (repS c (some false)) b4)
    (lo := b3) (hi := b4) (lo' := b) (hi' := b + polyBuildWidth c k)
    (by unfold sub polyBuildProg; dsimp only [b1, b2, b3, b4]; try simp only [List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · have := wseqProg_q_range [none, some false] b u hu; dsimp [b3, b2, b1] at this ⊢; omega
      · have := powLoopProg_q_range b1 k u hu; dsimp [b3, b2, b1]; omega
      · have := wseqProg_q_range (none :: repS c (some false)) b2 u hu
        simp only [List.length_cons, repS_length] at this; dsimp [b3, b2, b1]; omega)
    (by dsimp [b3, b2, b1]; omega) (by dsimp [b4, b3, b2, b1, polyBuildWidth]; omega)
    (by simpa [b4] using hM_raw)
  obtain ⟨wr', hwr'_bl, hW3_raw⟩ := run_wseq_in (repS c (some false)) b4 xt yt
    (repS (N ^ k * c) (some false) ++ none :: repS c (some false) ++ none ::
      repS (N ^ k) (some true) ++ none :: repS N (some false) ++ none :: blocksWL garb ++ L) wr4 hwr4_bl
  have hW3 := RunsIn.embed (full := sub)
    (p1 := wseqProg [none, some false] b ++ powLoopProg b1 k ++ wseqProg (none :: repS c (some false)) b2 ++ mulProg b3)
    (sub := wseqProg (repS c (some false)) b4) (p2 := [])
    (lo := b4) (hi := b4 + c) (lo' := b) (hi' := b + polyBuildWidth c k)
    (by unfold sub polyBuildProg; dsimp only [b1, b2, b3, b4]; simp only [List.append_nil, List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with ((hu | hu) | hu) | hu
      · have := wseqProg_q_range [none, some false] b u hu; dsimp [b4, b3, b2, b1] at this ⊢; omega
      · have := powLoopProg_q_range b1 k u hu; dsimp [b4, b3, b2, b1]; omega
      · have := wseqProg_q_range (none :: repS c (some false)) b2 u hu
        simp only [List.length_cons, repS_length] at this; dsimp [b4, b3, b2, b1]; omega
      · have := mulProg_q_range b3 u hu; dsimp [b4, b3, b2, b1]; omega)
    (by dsimp [b4, b3, b2, b1]; omega) (by dsimp [b4, b3, b2, b1, polyBuildWidth]; omega)
    (by simpa [repS_length] using hW3_raw)
  have hs1 := RunsIn.trans_eq hW1 (by dsimp [b1]; simp [repS_succ, repS_zero, List.append_assoc]) hL
  have hs2 := RunsIn.trans_eq hs1 (by dsimp [b2, b1]; simp [List.append_assoc]) hW2
  have hs3 := RunsIn.trans_eq hs2 (by dsimp [b3, b2, b1]; simp [repS_reverse, List.append_assoc]) hM
  have hs4 := RunsIn.trans_eq hs3 (by dsimp [b4, b3, b2, b1]) hW3
  let mid : List (List Sym) := [repS c (some false), repS (N ^ k) (some true), repS N (some false)] ++ garb
  have hmid_nb : allNbL mid :=
    allNbL_cons (nbL_repS (by simp))
      (allNbL_cons (nbL_repS (by simp))
        (allNbL_cons (nbL_repS (by simp)) hgarb_nb))
  have hmul_le := mulSteps_le (N ^ k) c
  refine ⟨2 + stL + (c + 1) + mulSteps (N ^ k) c + c,
    mid, wr', hmid_nb, by simp [mid, hgarb_len]; try omega, ?_, ?_, hwr'_bl, ?_⟩
  · simp [mid, blocksLen, repS_length, polyMidBound]; omega
  · dsimp only [polyBuildBound]
    omega
  · refine RunsIn.cast rfl ?_ hs4
    have hpoly_eq : polyB c k N = c + N ^ k * c := by simp [polyB, Nat.mul_comm, Nat.add_comm]
    have hrev1 : repS c (some false) ++ repS (N ^ k * c) (some false) =
        repS (polyB c k N) (some false) := by
      rw [← repS_add, hpoly_eq]
    have hst_end : b4 + c = b + polyBuildWidth c k := by dsimp [b4, b3, b2, b1, polyBuildWidth]; omega
    rw [hst_end, repS_reverse, ← List.append_assoc, hrev1]
    simp [mid, blocksWL, blocksWL_append, repS_reverse, List.append_assoc]

-- ── 4G. 雙輸入帶掃描器 `scanXYProg`（狀態 `0` 與 `[3, 9)`）──────────────────

def scanXYProg (exit : Nat) : Program :=
  [ vT 0 3 none none none false false Move.R (some none),
    vT 3 4 (some (some false)) none none true false Move.R (some (some true)),
    vT 3 5 (some (some true)) none none true false Move.R (some (some true)),
    vT 3 6 (some none) none none false false Move.R (some none),
    vT 4 3 none none none false false Move.R (some (some false)),
    vT 5 3 none none none false false Move.R (some (some true)),
    vT 6 7 none (some (some false)) none false true Move.R (some (some true)),
    vT 6 8 none (some (some true)) none false true Move.R (some (some true)),
    vT 6 exit none (some none) none false false Move.R (some none),
    vT 7 6 none none none false false Move.R (some (some false)),
    vT 8 6 none none none false false Move.R (some (some true)) ]

theorem scanXYProg_q_range (exit : Nat) :
    ∀ t ∈ scanXYProg exit, t.q < 9 ∧ t.q ≠ 1 ∧ t.q ≠ 2 := by
  intro t ht
  simp only [scanXYProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [vT]; try omega)

private theorem scanXY_scanX (exit : Nat) :
    ∀ (rem acc : List Bool) (xl : List Sym) (yt : Tape) (wr : List Sym), blL wr →
      ∃ xl' wr', blL wr' ∧
        RunsIn (scanXYProg exit) 0 9 (2 * rem.length + 1)
          (wcfg 3 (roTape xl rem) yt ((encUnmarked acc).reverse ++ [none]) none wr)
          (wcfg 6 (roTape xl' []) yt (none :: (encUnmarked (acc ++ rem)).reverse ++ [none]) none wr') := by
  intro rem
  induction rem with
  | nil =>
      intro acc xl yt wr hwr
      refine ⟨xl, wr.tail, blL_tail hwr, ?_⟩
      refine vcfg_step (tr := vT 3 6 (some none) none none false false Move.R (some none))
        (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega) ?_ ?_
      · unfold scanXYProg; ver_skip_ne
        rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
        rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
        rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
      · simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd hwr]
  | cons b r ih =>
      intro acc xl yt wr hwr
      have h12 : ∃ wr1, blL wr1 ∧
          RunsIn (scanXYProg exit) 0 9 2
            (wcfg 3 (roTape xl (b :: r)) yt ((encUnmarked acc).reverse ++ [none]) none wr)
            (wcfg 3 (roTape (some b :: xl) r) yt ((encUnmarked (acc ++ [b])).reverse ++ [none]) none wr1) := by
        cases b
        · have hstep1 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 3 (roTape xl (false :: r)) yt ((encUnmarked acc).reverse ++ [none]) none wr)
              (wcfg 4 (roTape (some false :: xl) r) yt (some true :: (encUnmarked acc).reverse ++ [none]) none wr.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, rightMove_roTape, writeCell, blL_hd hwr])
          have hstep2 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 4 (roTape (some false :: xl) r) yt (some true :: (encUnmarked acc).reverse ++ [none]) none wr.tail)
              (wcfg 3 (roTape (some false :: xl) r) yt (some false :: some true :: (encUnmarked acc).reverse ++ [none]) none wr.tail.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr)])
          refine ⟨wr.tail.tail, blL_tail (blL_tail hwr), ?_⟩
          have htot := RunsIn.trans hstep1 hstep2
          exact RunsIn.cast rfl (by simp [encUnmarked_append, encUnmarked, List.flatMap_cons, List.append_assoc]) htot
        · have hstep1 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 3 (roTape xl (true :: r)) yt ((encUnmarked acc).reverse ++ [none]) none wr)
              (wcfg 5 (roTape (some true :: xl) r) yt (some true :: (encUnmarked acc).reverse ++ [none]) none wr.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, rightMove_roTape, writeCell, blL_hd hwr])
          have hstep2 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 5 (roTape (some true :: xl) r) yt (some true :: (encUnmarked acc).reverse ++ [none]) none wr.tail)
              (wcfg 3 (roTape (some true :: xl) r) yt (some true :: some true :: (encUnmarked acc).reverse ++ [none]) none wr.tail.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr)])
          refine ⟨wr.tail.tail, blL_tail (blL_tail hwr), ?_⟩
          have htot := RunsIn.trans hstep1 hstep2
          exact RunsIn.cast rfl (by simp [encUnmarked_append, encUnmarked, List.flatMap_cons, List.append_assoc]) htot
      obtain ⟨wr1, hwr1_bl, h12_run⟩ := h12
      obtain ⟨xl', wr', hwr'_bl, hrec⟩ := ih (acc ++ [b]) (some b :: xl) yt wr1 hwr1_bl
      have htot := RunsIn.trans h12_run hrec
      have hlen : 2 + (2 * r.length + 1) = 2 * (b :: r).length + 1 := by simp; omega
      rw [hlen] at htot
      exact ⟨xl', wr', hwr'_bl, by simpa [List.append_assoc] using htot⟩

private theorem scanXY_scanY (exit : Nat) :
    ∀ (rem acc : List Bool) (xt : Tape) (yl W0 wr : List Sym), blL wr →
      ∃ yl' wr', blL wr' ∧
        RunsIn (scanXYProg exit) 0 9 (2 * rem.length + 1)
          (wcfg 6 xt (roTape yl rem) ((encUnmarked acc).reverse ++ W0) none wr)
          (wcfg exit xt (roTape yl' []) (none :: (encUnmarked (acc ++ rem)).reverse ++ W0) none wr') := by
  intro rem
  induction rem with
  | nil =>
      intro acc xt yl W0 wr hwr
      refine ⟨yl, wr.tail, blL_tail hwr, ?_⟩
      refine vcfg_step (tr := vT 6 exit none (some none) none false false Move.R (some none))
        (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega) ?_ ?_
      · unfold scanXYProg; ver_skip_ne
        rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
        rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
        rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
      · simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd hwr]
  | cons b r ih =>
      intro acc xt yl W0 wr hwr
      have h12 : ∃ wr1, blL wr1 ∧
          RunsIn (scanXYProg exit) 0 9 2
            (wcfg 6 xt (roTape yl (b :: r)) ((encUnmarked acc).reverse ++ W0) none wr)
            (wcfg 6 xt (roTape (some b :: yl) r) ((encUnmarked (acc ++ [b])).reverse ++ W0) none wr1) := by
        cases b
        · have hstep1 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 6 xt (roTape yl (false :: r)) ((encUnmarked acc).reverse ++ W0) none wr)
              (wcfg 7 xt (roTape (some false :: yl) r) (some true :: (encUnmarked acc).reverse ++ W0) none wr.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, rightMove_roTape, writeCell, blL_hd hwr])
          have hstep2 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 7 xt (roTape (some false :: yl) r) (some true :: (encUnmarked acc).reverse ++ W0) none wr.tail)
              (wcfg 6 xt (roTape (some false :: yl) r) (some false :: some true :: (encUnmarked acc).reverse ++ W0) none wr.tail.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr)])
          refine ⟨wr.tail.tail, blL_tail (blL_tail hwr), ?_⟩
          have htot := RunsIn.trans hstep1 hstep2
          exact RunsIn.cast rfl (by simp [encUnmarked_append, encUnmarked, List.flatMap_cons, List.append_assoc]) htot
        · have hstep1 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 6 xt (roTape yl (true :: r)) ((encUnmarked acc).reverse ++ W0) none wr)
              (wcfg 8 xt (roTape (some true :: yl) r) (some true :: (encUnmarked acc).reverse ++ W0) none wr.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_neg _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])]
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, rightMove_roTape, writeCell, blL_hd hwr])
          have hstep2 : RunsIn (scanXYProg exit) 0 9 1
              (wcfg 8 xt (roTape (some true :: yl) r) (some true :: (encUnmarked acc).reverse ++ W0) none wr.tail)
              (wcfg 6 xt (roTape (some true :: yl) r) (some true :: some true :: (encUnmarked acc).reverse ++ W0) none wr.tail.tail) :=
            vcfg_step
              (by dsimp [wcfg]; omega) (by dsimp [wcfg]; omega)
              (by unfold scanXYProg; ver_skip_ne
                  rw [firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, wcfg, roTape])])
              (by simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, blL_hd (blL_tail hwr)])
          refine ⟨wr.tail.tail, blL_tail (blL_tail hwr), ?_⟩
          have htot := RunsIn.trans hstep1 hstep2
          exact RunsIn.cast rfl (by simp [encUnmarked_append, encUnmarked, List.flatMap_cons, List.append_assoc]) htot
      obtain ⟨wr1, hwr1_bl, h12_run⟩ := h12
      obtain ⟨yl', wr', hwr'_bl, hrec⟩ := ih (acc ++ [b]) xt (some b :: yl) W0 wr1 hwr1_bl
      have htot := RunsIn.trans h12_run hrec
      have hlen : 2 + (2 * r.length + 1) = 2 * (b :: r).length + 1 := by simp; omega
      rw [hlen] at htot
      exact ⟨yl', wr', hwr'_bl, by simpa [List.append_assoc] using htot⟩

theorem scanXYProg_run (exit : Nat) (x y : List Bool) :
    ∃ steps xt1 yt1 wr1, blL wr1 ∧ steps ≤ 2 * (x.length + y.length) + 4 ∧
      RunsIn (scanXYProg exit) 0 9 steps (initConfig x y)
        (wcfg exit xt1 yt1 (blocksWL [repS 0 (some false), encUnmarked y, encUnmarked x]) none wr1) := by
  have hboot : RunsIn (scanXYProg exit) 0 9 1
      (initConfig x y) (wcfg 3 (roTape [] x) (roTape [] y) ((encUnmarked []).reverse ++ [none]) none []) := by
    refine vcfg_step (tr := vT 0 3 none none none false false Move.R (some none))
      (by simp [initConfig]) (by simp [initConfig]) ?_ ?_
    · unfold scanXYProg
      exact firstMatch_pos _ _ _ (by simp [vT, enabled, optMatch, initConfig])
    · rw [initConfig, ofStr_eq_roTape x, ofStr_eq_roTape y]
      simp [applyTrans, vT, wcfg, moveTape, rightMove, writeCell, encUnmarked, ofStr, hd]
  obtain ⟨xl1, wr1, hwr1_bl, hx⟩ := scanXY_scanX exit x [] [] (roTape [] y) [] blL_nil
  obtain ⟨yl1, wr2, hwr2_bl, hy⟩ :=
    scanXY_scanY exit y [] (roTape xl1 []) [] (none :: (encUnmarked ([] ++ x)).reverse ++ [none]) wr1 hwr1_bl
  have h1 := RunsIn.trans hboot hx
  have h2 := RunsIn.trans_eq h1 (by simp [encUnmarked]) hy
  refine ⟨1 + (2 * x.length + 1) + (2 * y.length + 1), roTape xl1 [], roTape yl1 [], wr2, hwr2_bl, by omega, ?_⟩
  exact RunsIn.cast rfl (by simp [blocksWL, repS_zero, List.append_assoc]) h2

-- ── 4H. 右工作帶起始雙空白準備元件 `prepWRProg`（寬度 4）────────────────────

def prepWRProg (b exit : Nat) : Program :=
  [ mT b (b + 1) none Move.R (some none),
    mT (b + 1) (b + 2) none Move.R (some (some false)),
    mT (b + 2) (b + 3) none Move.L (some (some false)),
    mT (b + 3) exit none Move.L none ]

theorem prepWRProg_q_range (b exit : Nat) :
    ∀ t ∈ prepWRProg b exit, b ≤ t.q ∧ t.q < b + 4 := by
  intro t ht
  simp only [prepWRProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> (simp [mT_q]; try omega)

theorem prepWRProg_run (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) (hwr : blL wr) :
    ∃ wr', blL wr' ∧
      RunsIn (prepWRProg b exit) b (b + 4) 4
        (wcfg b xt yt wl none wr)
        (wcfg exit xt yt wl none (encWR (ofStr [] : Tape).cur (ofStr [] : Tape).right ++ wr')) := by
  let sub := prepWRProg b exit
  have h1 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 4) (by omega) (by omega)
    (by unfold sub prepWRProg; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_wR_bl (q := b) (q' := b + 1) (d := none) (b := none) (c0 := none) (xt := xt) (yt := yt) wl wr hwr)
  have h2 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 4) (by omega) (by omega)
    (by unfold sub prepWRProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_wR_bl (q := b + 1) (q' := b + 2) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
      (none :: wl) wr.tail (blL_tail hwr))
  have h3 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 4) (by omega) (by omega)
    (by unfold sub prepWRProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_Lw (q := b + 2) (q' := b + 3) (d := none) (b := some false) (c0 := none) (xt := xt) (yt := yt)
      (some false :: none :: wl) wr.tail.tail)
  have h4 := RunsIn.singleW (sub := sub) (lo := b) (hi := b + 4) (by omega) (by omega)
    (by unfold sub prepWRProg; skip_ne; rw [firstMatch_pos _ _ _ (enT_any _ _)])
    (applyT_L (q := b + 3) (q' := exit) (d := none) (c0 := some false) (xt := xt) (yt := yt)
      (none :: wl) (some false :: wr.tail.tail))
  have hs1 := RunsIn.trans h1 h2
  have hs2 := RunsIn.trans hs1 h3
  have hs3 := RunsIn.trans hs2 h4
  refine ⟨wr.tail.tail, blL_tail (blL_tail hwr), ?_⟩
  exact RunsIn.cast rfl (by simp [encWR, encSym, ofStr, hd]) hs3

-- ── 4I. 完整前置器 `evalPreProg`、`evalPadProg` 與無介面 PH 坍塌 ───────────────

def evalPreP1End (c k : Nat) : Nat :=
  9 + pairCountWidth 0 + pairCountWidth 1 + polyBuildWidth c k

def evalPrePart1 (c k : Nat) : Program :=
  let s_c1 := 9
  let s_c2 := s_c1 + pairCountWidth 0
  let s_pb := s_c2 + pairCountWidth 1
  scanXYProg s_c1 ++
  pairCountProg s_c1 0 s_c2 ++
  pairCountProg s_c2 1 s_pb ++
  polyBuildProg s_pb c k

theorem evalPrePart1_q_range (c k : Nat) :
    ∀ t ∈ evalPrePart1 c k, t.q < evalPreP1End c k ∧ t.q ≠ 1 ∧ t.q ≠ 2 := by
  intro t ht
  unfold evalPrePart1 at ht
  simp only [List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · have := scanXYProg_q_range 9 t ht
    simp only [evalPreP1End]; omega
  · have := pairCountProg_q_range 9 0 (9 + pairCountWidth 0) t ht
    simp only [evalPreP1End]; omega
  · have := pairCountProg_q_range (9 + pairCountWidth 0) 1 (9 + pairCountWidth 0 + pairCountWidth 1) t ht
    simp only [evalPreP1End]; omega
  · have := polyBuildProg_q_range (9 + pairCountWidth 0 + pairCountWidth 1) c k t ht
    simp only [evalPreP1End]; omega

def evalP1Bound (c k N : Nat) : Nat :=
  (2 * N + 4) +
  (N + 1) * (4 * (0 + N + 0 + 2 * N) + 20) +
  (N + 1) * (4 * (N + N + (2 * N + 1) + 2 * N) + 20) +
  polyBuildBound c k N

theorem poly_evalP1Bound (c k : Nat) : Poly (evalP1Bound c k) := by
  unfold evalP1Bound
  have h1 : Poly (fun N => 2 * N + 4) := poly_add_const (poly_const_mul 2 poly_id) 4
  have h2 : Poly (fun N => (N + 1) * (4 * (0 + N + 0 + 2 * N) + 20)) :=
    poly_mul (poly_add_const poly_id 1)
      (poly_add_const (poly_const_mul 4 (poly_add (poly_add (poly_add (poly_const 0) poly_id) (poly_const 0)) (poly_const_mul 2 poly_id))) 20)
  have h3 : Poly (fun N => (N + 1) * (4 * (N + N + (2 * N + 1) + 2 * N) + 20)) :=
    poly_mul (poly_add_const poly_id 1)
      (poly_add_const (poly_const_mul 4 (poly_add (poly_add (poly_add poly_id poly_id) (poly_add_const (poly_const_mul 2 poly_id) 1)) (poly_const_mul 2 poly_id))) 20)
  exact poly_add (poly_add (poly_add h1 h2) h3) (poly_polyBuildBound c k)

private theorem evalPrePart1_run (c k : Nat) (x y : List Bool) :
    ∃ steps mid xt1 yt1 wr1,
      allNbL mid ∧ mid.length = 2 * k + 3 ∧ blocksLen mid ≤ polyMidBound c k (x.length + y.length) ∧
      blL wr1 ∧ steps ≤ evalP1Bound c k (x.length + y.length) ∧
      RunsIn (evalPrePart1 c k) 0 (evalPreP1End c k) steps (initConfig x y)
        (wcfg (evalPreP1End c k) xt1 yt1
          (blocksWL ([repS (polyB c k (x.length + y.length)) (some false)] ++ mid ++ [encMarked y, encMarked x])) none wr1) := by
  let sub := evalPrePart1 c k
  let s_c1 := 9
  let s_c2 := s_c1 + pairCountWidth 0
  let s_pb := s_c2 + pairCountWidth 1
  obtain ⟨st0, xt1, yt1, wr0, hwr0_bl, hle0, h0_raw⟩ := scanXYProg_run s_c1 x y
  have h0 := RunsIn.embed (full := sub)
    (p1 := []) (sub := scanXYProg s_c1)
    (p2 := pairCountProg s_c1 0 s_c2 ++ pairCountProg s_c2 1 s_pb ++ polyBuildProg s_pb c k)
    (lo := 0) (hi := 9) (lo' := 0) (hi' := evalPreP1End c k)
    (by unfold sub evalPrePart1; dsimp only [s_c1, s_c2, s_pb]; simp only [List.nil_append, List.append_assoc])
    (fun _ h => by simp at h) (by omega) (by dsimp [evalPreP1End]; omega) h0_raw
  obtain ⟨st1, wr1, hwr1_bl, hle1, h1_raw⟩ :=
    pairCountProg_run s_c1 0 s_c2 [] allNbL_nil rfl y 0 xt1 yt1 (blocksWL [encUnmarked x]) wr0 hwr0_bl
  have h1 := RunsIn.embed (full := sub)
    (p1 := scanXYProg s_c1) (sub := pairCountProg s_c1 0 s_c2)
    (p2 := pairCountProg s_c2 1 s_pb ++ polyBuildProg s_pb c k)
    (lo := s_c1) (hi := s_c2) (lo' := 0) (hi' := evalPreP1End c k)
    (by unfold sub evalPrePart1; dsimp only [s_c1, s_c2, s_pb]; simp only [List.append_assoc])
    (fun u hu => by have := scanXYProg_q_range s_c1 u hu; dsimp [s_c1]; omega)
    (by dsimp [s_c1]; omega) (by dsimp [s_c2, s_c1, evalPreP1End]; omega)
    (by simpa [s_c2, s_c1] using h1_raw)
  obtain ⟨st2, wr2, hwr2_bl, hle2, h2_raw⟩ :=
    pairCountProg_run s_c2 1 s_pb [encMarked y] (allNbL_cons (nbL_encMarked y) allNbL_nil) rfl x y.length xt1 yt1 [] wr1 hwr1_bl
  have h2 := RunsIn.embed (full := sub)
    (p1 := scanXYProg s_c1 ++ pairCountProg s_c1 0 s_c2) (sub := pairCountProg s_c2 1 s_pb)
    (p2 := polyBuildProg s_pb c k)
    (lo := s_c2) (hi := s_pb) (lo' := 0) (hi' := evalPreP1End c k)
    (by unfold sub evalPrePart1; dsimp only [s_c1, s_c2, s_pb]; try simp only [List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with hu | hu
      · have := scanXYProg_q_range s_c1 u hu; dsimp [s_c2, s_c1]; omega
      · have := pairCountProg_q_range s_c1 0 s_c2 u hu; dsimp [s_c2, s_c1]; omega)
    (by dsimp [s_c2, s_c1]; omega) (by dsimp [s_pb, s_c2, s_c1, evalPreP1End]; omega)
    (by simpa [s_pb, s_c2, s_c1] using h2_raw)
  obtain ⟨st3, mid, wr3, hmid_nb, hmid_len, hmid_bl_le, hle3, hwr3_bl, h3_raw⟩ :=
    polyBuildProg_run s_pb c k (x.length + y.length) xt1 yt1 (blocksWL [encMarked y, encMarked x]) wr2 hwr2_bl
  have h3 := RunsIn.embed (full := sub)
    (p1 := scanXYProg s_c1 ++ pairCountProg s_c1 0 s_c2 ++ pairCountProg s_c2 1 s_pb)
    (sub := polyBuildProg s_pb c k) (p2 := [])
    (lo := s_pb) (hi := evalPreP1End c k) (lo' := 0) (hi' := evalPreP1End c k)
    (by unfold sub evalPrePart1; dsimp only [s_c1, s_c2, s_pb]; simp only [List.append_nil, List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · have := scanXYProg_q_range s_c1 u hu; dsimp [s_pb, s_c2, s_c1]; omega
      · have := pairCountProg_q_range s_c1 0 s_c2 u hu; dsimp [s_pb, s_c2, s_c1]; omega
      · have := pairCountProg_q_range s_c2 1 s_pb u hu; dsimp [s_pb, s_c2, s_c1]; omega)
    (by dsimp [s_pb, s_c2, s_c1]; omega) (by dsimp [s_pb, s_c2, s_c1, evalPreP1End]; omega)
    (by simpa [s_pb, s_c2, s_c1, evalPreP1End] using h3_raw)
  have hs1 := RunsIn.trans_eq h0 (by simp [s_c1, blocksWL_append, blocksWL, List.append_assoc]) h1
  have hs2 := RunsIn.trans_eq hs1 (by simp [blocksWL_append, blocksWL, List.append_assoc]) h2
  have hs3 := RunsIn.trans_eq hs2
    (by simp [blocksWL_append, blocksWL, repS_reverse, Nat.add_comm x.length y.length, List.append_assoc]) h3
  refine ⟨st0 + st1 + st2 + st3, mid, xt1, yt1, wr3, hmid_nb, hmid_len, hmid_bl_le, hwr3_bl, ?_, ?_⟩
  · dsimp only [evalP1Bound]
    simp only [blocksLen, encMarked_len, List.length_nil] at hle1 hle2
    have hxy_le : (y.length + 1) ≤ (x.length + y.length + 1) := by omega
    have hx_le : (x.length + 1) ≤ (x.length + y.length + 1) := by omega
    have hmul1 : (y.length + 1) * (4 * (0 + y.length + 0 + 2 * y.length) + 20) ≤
        (x.length + y.length + 1) * (4 * (0 + (x.length + y.length) + 0 + 2 * (x.length + y.length)) + 20) :=
      Nat.mul_le_mul hxy_le (by omega)
    have hmul2 : (x.length + 1) * (4 * (y.length + x.length + (2 * y.length + 1) + 2 * x.length) + 20) ≤
        (x.length + y.length + 1) * (4 * ((x.length + y.length) + (x.length + y.length) + (2 * (x.length + y.length) + 1) + 2 * (x.length + y.length)) + 20) :=
      Nat.mul_le_mul hx_le (by omega)
    have hle1' := Nat.le_trans hle1 hmul1
    have hle2' := Nat.le_trans hle2 hmul2
    omega
  · exact RunsIn.cast rfl (by simp [evalPreP1End, blocksWL_append, blocksWL, repS_reverse, List.append_assoc]) hs3

def evalPreP2End (b k : Nat) : Nat :=
  b + 1 + pairEmitWidth (2 * k + 5) + 4 + pairEmitWidth (2 * k + 4)

def evalPrePart2 (b k : Nat) : Program :=
  let b1 := b + 1
  let b2 := b1 + pairEmitWidth (2 * k + 5)
  let b3 := b2 + 4
  let sP2 := b3 + pairEmitWidth (2 * k + 4)
  wseqProg [none] b ++
  pairEmitROBitsProg b1 (2 * k + 5) b2 ++
  wseqProg (encRO 0 [false, false]) b2 ++
  pairEmitROBitsProg b3 (2 * k + 4) sP2

theorem evalPrePart2_q_range (b k : Nat) :
    ∀ t ∈ evalPrePart2 b k, b ≤ t.q ∧ t.q < evalPreP2End b k := by
  intro t ht
  unfold evalPrePart2 at ht
  simp only [List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · have := wseqProg_q_range [none] b t ht; simp [evalPreP2End] at this ⊢; omega
  · have := pairEmitROBitsProg_q_range (b + 1) (2 * k + 5) _ t ht; simp [evalPreP2End]; omega
  · have := wseqProg_q_range (encRO 0 [false, false]) (b + 1 + pairEmitWidth (2 * k + 5)) t ht
    simp [evalPreP2End, encRO, repS_zero, List.flatMap_cons] at this ⊢; omega
  · have := pairEmitROBitsProg_q_range (b + 1 + pairEmitWidth (2 * k + 5) + 4) (2 * k + 4) _ t ht
    simp [evalPreP2End]; omega

def evalP2Bound (c k N : Nat) : Nat :=
  1 +
  (N + 1) * (4 * (0 + 4 * N + (polyB c k N + 1 + polyMidBound c k N + (2 * N + 1)) + 2 * N) + 30) +
  4 +
  (N + 1) * (4 * ((4 * N + 4) + 4 * N + (polyB c k N + 1 + polyMidBound c k N) + 2 * N) + 30)

theorem poly_evalP2Bound (c k : Nat) : Poly (evalP2Bound c k) := by
  unfold evalP2Bound
  have h1 : Poly (fun N => 1 + (N + 1) * (4 * (0 + 4 * N + (polyB c k N + 1 + polyMidBound c k N + (2 * N + 1)) + 2 * N) + 30)) :=
    poly_add (poly_const 1)
      (poly_mul (poly_add_const poly_id 1)
        (poly_add_const (poly_const_mul 4
          (poly_add (poly_add (poly_add (poly_const 0) (poly_const_mul 4 poly_id))
            (poly_add (poly_add (poly_add_const (poly_polyB c k) 1) (poly_polyMidBound c k)) (poly_add_const (poly_const_mul 2 poly_id) 1)))
            (poly_const_mul 2 poly_id))) 30))
  have h2 : Poly (fun N => (N + 1) * (4 * ((4 * N + 4) + 4 * N + (polyB c k N + 1 + polyMidBound c k N) + 2 * N) + 30)) :=
    poly_mul (poly_add_const poly_id 1)
      (poly_add_const (poly_const_mul 4
        (poly_add (poly_add (poly_add (poly_add_const (poly_const_mul 4 poly_id) 4) (poly_const_mul 4 poly_id))
          (poly_add (poly_add_const (poly_polyB c k) 1) (poly_polyMidBound c k)))
          (poly_const_mul 2 poly_id))) 30)
  exact poly_add (poly_add_const h1 4) h2

private theorem evalPrePart2_run (b c k : Nat) (x y : List Bool)
    (mid : List (List Sym)) (hmid_nb : allNbL mid) (hmid_len : mid.length = 2 * k + 3)
    (hmid_bl : blocksLen mid ≤ polyMidBound c k (x.length + y.length))
    (xt yt : Tape) (wr : List Sym) (hwr : blL wr) :
    ∃ steps wr', blL wr' ∧ steps ≤ evalP2Bound c k (x.length + y.length) ∧
      RunsIn (evalPrePart2 b k) b (evalPreP2End b k) steps
        (wcfg b xt yt
          (blocksWL ([repS (polyB c k (x.length + y.length)) (some false)] ++ mid ++ [encMarked y, encMarked x])) none wr)
        (wcfg (evalPreP2End b k) xt yt
          ((encRO 0 (encBits x ++ [false, false] ++ encBits y)).reverse ++ none ::
            repS (polyB c k (x.length + y.length)) (some false) ++ none :: blocksWL (mid ++ [encUnmarked y, encUnmarked x]))
          none wr') := by
  let sub := evalPrePart2 b k
  let b1 := b + 1
  let b2 := b1 + pairEmitWidth (2 * k + 5)
  let b3 := b2 + 4
  let sP2 := b3 + pairEmitWidth (2 * k + 4)
  let M := polyB c k (x.length + y.length)
  obtain ⟨wr1, hwr1_bl, hW0_raw⟩ := run_wseq_in [none] b xt yt
    (blocksWL ([repS M (some false)] ++ mid ++ [encMarked y, encMarked x])) wr hwr
  have hW0 := RunsIn.embed (full := sub)
    (p1 := []) (sub := wseqProg [none] b)
    (p2 := pairEmitROBitsProg b1 (2 * k + 5) b2 ++ wseqProg (encRO 0 [false, false]) b2 ++ pairEmitROBitsProg b3 (2 * k + 4) sP2)
    (lo := b) (hi := b1) (lo' := b) (hi' := evalPreP2End b k)
    (by unfold sub evalPrePart2; dsimp only [b1, b2, b3, sP2]; simp only [List.nil_append, List.append_assoc])
    (fun _ h => by simp at h) (by omega) (by dsimp [b1, evalPreP2End]; omega)
    (by simpa [b1] using hW0_raw)
  let front1 := repS M (some false) :: mid ++ [encMarked y]
  have hf1_nb : allNbL front1 :=
    allNbL_cons (nbL_repS (by simp)) (allNbL_append hmid_nb (allNbL_cons (nbL_encMarked y) allNbL_nil))
  have hf1_len : front1.length = 2 * k + 5 := by simp [front1, hmid_len]; try omega
  obtain ⟨st1, wr2, hwr2_bl, hle1, h1_raw⟩ :=
    pairEmitROBitsProg_run b1 (2 * k + 5) b2 [] nbL_nil front1 hf1_nb hf1_len x xt yt [] wr1 hwr1_bl
  have h1 := RunsIn.embed (full := sub)
    (p1 := wseqProg [none] b) (sub := pairEmitROBitsProg b1 (2 * k + 5) b2)
    (p2 := wseqProg (encRO 0 [false, false]) b2 ++ pairEmitROBitsProg b3 (2 * k + 4) sP2)
    (lo := b1) (hi := b2) (lo' := b) (hi' := evalPreP2End b k)
    (by unfold sub evalPrePart2; dsimp only [b1, b2, b3, sP2]; simp only [List.append_assoc])
    (fun u hu => by have := wseqProg_q_range [none] b u hu; dsimp [b1] at this ⊢; omega)
    (by dsimp [b1]; omega) (by dsimp [b2, b1, evalPreP2End]; omega) h1_raw
  obtain ⟨wr3, hwr3_bl, hW1_raw⟩ := run_wseq_in (encRO 0 [false, false]) b2 xt yt
    (blocksWL (([] ++ encRO 0 (encBits x)) :: front1 ++ [encUnmarked x])) wr2 hwr2_bl
  have hW1 := RunsIn.embed (full := sub)
    (p1 := wseqProg [none] b ++ pairEmitROBitsProg b1 (2 * k + 5) b2)
    (sub := wseqProg (encRO 0 [false, false]) b2) (p2 := pairEmitROBitsProg b3 (2 * k + 4) sP2)
    (lo := b2) (hi := b3) (lo' := b) (hi' := evalPreP2End b k)
    (by unfold sub evalPrePart2; dsimp only [b1, b2, b3, sP2]; try simp only [List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with hu | hu
      · have := wseqProg_q_range [none] b u hu; dsimp [b2, b1] at this ⊢; omega
      · have := pairEmitROBitsProg_q_range b1 (2 * k + 5) b2 u hu; dsimp [b2, b1]; omega)
    (by dsimp [b2, b1]; omega) (by dsimp [b3, b2, b1, evalPreP2End]; omega)
    (by simpa [b3, encRO, repS_zero, List.flatMap_cons] using hW1_raw)
  let out1 := encRO 0 (encBits x ++ [false, false])
  let front2 := repS M (some false) :: mid
  have hout1_nb : nbL out1 := nbL_encRO 0 _
  have hf2_nb : allNbL front2 := allNbL_cons (nbL_repS (by simp)) hmid_nb
  have hf2_len : front2.length = 2 * k + 4 := by simp [front2, hmid_len]; try omega
  obtain ⟨st2, wr', hwr'_bl, hle2, h2_raw⟩ :=
    pairEmitROBitsProg_run b3 (2 * k + 4) sP2 out1 hout1_nb front2 hf2_nb hf2_len y xt yt (blocksWL [encUnmarked x]) wr3 hwr3_bl
  have h2 := RunsIn.embed (full := sub)
    (p1 := wseqProg [none] b ++ pairEmitROBitsProg b1 (2 * k + 5) b2 ++ wseqProg (encRO 0 [false, false]) b2)
    (sub := pairEmitROBitsProg b3 (2 * k + 4) sP2) (p2 := [])
    (lo := b3) (hi := sP2) (lo' := b) (hi' := evalPreP2End b k)
    (by unfold sub evalPrePart2; dsimp only [b1, b2, b3, sP2]; simp only [List.append_nil, List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · have := wseqProg_q_range [none] b u hu; dsimp [b3, b2, b1] at this ⊢; omega
      · have := pairEmitROBitsProg_q_range b1 (2 * k + 5) b2 u hu; dsimp [b3, b2, b1]; omega
      · have := wseqProg_q_range (encRO 0 [false, false]) b2 u hu
        simp only [encRO_len, List.length_cons, List.length_nil] at this
        dsimp [b3, b2, b1] at this ⊢; omega)
    (by dsimp [b3, b2, b1]; omega) (by dsimp [sP2, b3, b2, b1, evalPreP2End]; omega) h2_raw
  have hs1 := RunsIn.trans_eq hW0
    (by dsimp [b1]; simp [front1, blocksWL_append, blocksWL, List.append_assoc]) h1
  have hs2 := RunsIn.trans_eq hs1 (by simp [encRO, repS_zero, blocksWL_append, blocksWL, List.append_assoc]) hW1
  have hs3 := RunsIn.trans_eq hs2
    (by simp [b3, out1, front2, front1, encRO, repS_zero, List.flatMap_append, blocksWL_append, blocksWL, List.append_assoc]) h2
  refine ⟨1 + st1 + 4 + st2, wr', hwr'_bl, ?_, ?_⟩
  · dsimp only [evalP2Bound]
    have hf1_bl : blocksLen front1 ≤ polyB c k (x.length + y.length) + 1 + polyMidBound c k (x.length + y.length) + (2 * (x.length + y.length) + 1) := by
      simp [front1, blocksLen_append, blocksLen, repS_length, encMarked_len]; omega
    have hf2_bl : blocksLen front2 ≤ polyB c k (x.length + y.length) + 1 + polyMidBound c k (x.length + y.length) := by
      simp [front2, blocksLen, repS_length]; omega
    have hout1_len : out1.length ≤ 4 * (x.length + y.length) + 4 := by
      simp [out1, encRO_len, encBits_len]; omega
    have hx_le : x.length + 1 ≤ x.length + y.length + 1 := by omega
    have hy_le : y.length + 1 ≤ x.length + y.length + 1 := by omega
    have hmul1 : (x.length + 1) * (4 * (0 + 4 * x.length + blocksLen front1 + 2 * x.length) + 30) ≤
        (x.length + y.length + 1) * (4 * (0 + 4 * (x.length + y.length) + (polyB c k (x.length + y.length) + 1 + polyMidBound c k (x.length + y.length) + (2 * (x.length + y.length) + 1)) + 2 * (x.length + y.length)) + 30) :=
      Nat.mul_le_mul hx_le (by omega)
    have hmul2 : (y.length + 1) * (4 * (out1.length + 4 * y.length + blocksLen front2 + 2 * y.length) + 30) ≤
        (x.length + y.length + 1) * (4 * ((4 * (x.length + y.length) + 4) + 4 * (x.length + y.length) + (polyB c k (x.length + y.length) + 1 + polyMidBound c k (x.length + y.length)) + 2 * (x.length + y.length)) + 30) :=
      Nat.mul_le_mul hy_le (by omega)
    simp only [List.length_nil] at hle1
    have hle1' := Nat.le_trans hle1 hmul1
    have hle2' := Nat.le_trans hle2 hmul2
    omega
  · exact RunsIn.cast rfl
      (by
        have hst_end : sP2 = evalPreP2End b k := by dsimp [sP2, b3, b2, b1, evalPreP2End]
        rw [hst_end]
        simp [M, out1, front2, encRO_zero_append, repS_reverse, blocksWL_append, blocksWL, List.append_assoc]
        have hro : encRO 0 (false :: false :: encBits y) = encRO 0 [false, false] ++ encRO 0 (encBits y) := by
          simpa using encRO_zero_append [false, false] (encBits y)
        rw [hro, List.reverse_append, List.append_assoc]) hs3

def evalPreP3End (b : Nat) : Nat := b + 19

def evalPrePart3 (b : Nat) : Program :=
  let q1 := b + 4
  let q2 := q1 + 9
  let q3 := q2 + 2
  let q4 := q3 + 4
  wseqProg (encRO 0 [false, false]) b ++
  unaryEmitROFalseProg q1 q2 ++
  wseqProg [none, none] q2 ++
  prepWRProg q3 q4

theorem evalPrePart3_q_range (b : Nat) :
    ∀ t ∈ evalPrePart3 b, b ≤ t.q ∧ t.q < evalPreP3End b := by
  intro t ht
  unfold evalPrePart3 at ht
  simp only [List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · have := wseqProg_q_range (encRO 0 [false, false]) b t ht
    simp [evalPreP3End, encRO, repS_zero, List.flatMap_cons] at this ⊢; omega
  · have := unaryEmitROFalseProg_q_range (b + 4) (b + 4 + 9) t ht
    simp [evalPreP3End]; omega
  · have := wseqProg_q_range [none, none] (b + 4 + 9) t ht
    simp [evalPreP3End] at this ⊢; omega
  · have := prepWRProg_q_range (b + 4 + 9 + 2) (b + 4 + 9 + 2 + 4) t ht
    simp [evalPreP3End]; omega

def evalP3Bound (c k N : Nat) : Nat :=
  4 + (polyB c k N + 1) * (4 * ((4 * N + 8) + 3 * polyB c k N) + 16) + 2 + 4

theorem poly_evalP3Bound (c k : Nat) : Poly (evalP3Bound c k) := by
  unfold evalP3Bound
  exact poly_add_const (poly_add_const
    (poly_add (poly_const 4)
      (poly_mul (poly_add_const (poly_polyB c k) 1)
        (poly_add_const (poly_const_mul 4
          (poly_add (poly_add_const (poly_const_mul 4 poly_id) 8) (poly_const_mul 3 (poly_polyB c k)))) 16))) 2) 4

private theorem evalPrePart3_run (b c k : Nat) (x y : List Bool)
    (mid : List (List Sym)) (xt yt : Tape) (wr : List Sym) (hwr : blL wr) :
    ∃ steps G wr', blL wr' ∧ steps ≤ evalP3Bound c k (x.length + y.length) ∧
      RunsIn (evalPrePart3 b) b (evalPreP3End b) steps
        (wcfg b xt yt
          ((encRO 0 (encBits x ++ [false, false] ++ encBits y)).reverse ++ none ::
            repS (polyB c k (x.length + y.length)) (some false) ++ none :: blocksWL (mid ++ [encUnmarked y, encUnmarked x]))
          none wr)
        (wcfg (evalPreP3End b) xt yt
          (simTapeWL G 0 0 (padEnc x y (polyB c k (x.length + y.length))) [] (ofStr []))
          none (encWR (ofStr [] : Tape).cur (ofStr [] : Tape).right ++ wr')) := by
  let sub := evalPrePart3 b
  let q1 := b + 4
  let q2 := q1 + 9
  let q3 := q2 + 2
  let q4 := q3 + 4
  let M := polyB c k (x.length + y.length)
  let Lbot := blocksWL (mid ++ [encUnmarked y, encUnmarked x])
  obtain ⟨wr1, hwr1_bl, hW1_raw⟩ := run_wseq_in (encRO 0 [false, false]) b xt yt
    ((encRO 0 (encBits x ++ [false, false] ++ encBits y)).reverse ++ none :: repS M (some false) ++ none :: Lbot)
    wr hwr
  have hW1 := RunsIn.embed (full := sub)
    (p1 := []) (sub := wseqProg (encRO 0 [false, false]) b)
    (p2 := unaryEmitROFalseProg q1 q2 ++ wseqProg [none, none] q2 ++ prepWRProg q3 q4)
    (lo := b) (hi := q1) (lo' := b) (hi' := evalPreP3End b)
    (by unfold sub evalPrePart3; dsimp only [q1, q2, q3, q4]; simp only [List.nil_append, List.append_assoc])
    (fun _ h => by simp at h) (by omega) (by dsimp [q1, evalPreP3End]; omega)
    (by simpa [q1, encRO, repS_zero, List.flatMap_cons] using hW1_raw)
  let out3 := encRO 0 (encBits x ++ [false, false] ++ encBits y ++ [false, false])
  obtain ⟨st1, wr2, hwr2_bl, hle1, h1_raw⟩ :=
    unaryEmitROFalseProg_run q1 q2 out3 (nbL_encRO 0 _) M xt yt Lbot wr1 hwr1_bl
  have h1 := RunsIn.embed (full := sub)
    (p1 := wseqProg (encRO 0 [false, false]) b) (sub := unaryEmitROFalseProg q1 q2)
    (p2 := wseqProg [none, none] q2 ++ prepWRProg q3 q4)
    (lo := q1) (hi := q2) (lo' := b) (hi' := evalPreP3End b)
    (by unfold sub evalPrePart3; dsimp only [q1, q2, q3, q4]; simp only [List.append_assoc])
    (fun u hu => by
      have := wseqProg_q_range (encRO 0 [false, false]) b u hu
      simp only [encRO_len, List.length_cons, List.length_nil] at this
      dsimp [q1] at this ⊢; omega)
    (by dsimp [q1]; omega) (by dsimp [q2, q1, evalPreP3End]; omega)
    (by simpa [q2, q1] using h1_raw)
  let G := repS M (some true) ++ none :: Lbot
  obtain ⟨wr3, hwr3_bl, hW2_raw⟩ := run_wseq_in [none, none] q2 xt yt
    ((encRO 0 (padEnc x y M)).reverse ++ none :: G) wr2 hwr2_bl
  have hW2 := RunsIn.embed (full := sub)
    (p1 := wseqProg (encRO 0 [false, false]) b ++ unaryEmitROFalseProg q1 q2)
    (sub := wseqProg [none, none] q2) (p2 := prepWRProg q3 q4)
    (lo := q2) (hi := q3) (lo' := b) (hi' := evalPreP3End b)
    (by unfold sub evalPrePart3; dsimp only [q1, q2, q3, q4]; try simp only [List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with hu | hu
      · have := wseqProg_q_range (encRO 0 [false, false]) b u hu
        simp only [encRO_len, List.length_cons, List.length_nil] at this
        dsimp [q2, q1] at this ⊢; omega
      · have := unaryEmitROFalseProg_q_range q1 q2 u hu; dsimp [q2, q1]; omega)
    (by dsimp [q2, q1]; omega) (by dsimp [q3, q2, q1, evalPreP3End]; omega)
    (by simpa [q3] using hW2_raw)
  obtain ⟨wr', hwr'_bl, hP_raw⟩ := prepWRProg_run q3 q4 xt yt
    (simTapeWL G 0 0 (padEnc x y M) [] (ofStr [])) wr3 hwr3_bl
  have hP := RunsIn.embed (full := sub)
    (p1 := wseqProg (encRO 0 [false, false]) b ++ unaryEmitROFalseProg q1 q2 ++ wseqProg [none, none] q2)
    (sub := prepWRProg q3 q4) (p2 := [])
    (lo := q3) (hi := q4) (lo' := b) (hi' := evalPreP3End b)
    (by unfold sub evalPrePart3; dsimp only [q1, q2, q3, q4]; simp only [List.append_nil, List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · have := wseqProg_q_range (encRO 0 [false, false]) b u hu
        simp only [encRO_len, List.length_cons, List.length_nil] at this
        dsimp [q3, q2, q1] at this ⊢; omega
      · have := unaryEmitROFalseProg_q_range q1 q2 u hu; dsimp [q3, q2, q1]; omega
      · have := wseqProg_q_range [none, none] q2 u hu; dsimp [q3, q2, q1] at this ⊢; omega)
    (by dsimp [q3, q2, q1]; omega) (by dsimp [q4, q3, q2, q1, evalPreP3End]; omega)
    (by simpa [q4] using hP_raw)
  have hs1 := RunsIn.trans_eq hW1
    (by simp [out3, encRO, repS_zero, List.flatMap_append, List.flatMap_cons, List.append_assoc]) h1
  have hs2 := RunsIn.trans_eq hs1
    (by dsimp [q2, q1]; simp [padEnc, out3, G, encRO, repS_zero, List.flatMap_append, List.append_assoc]) hW2
  have hs3 := RunsIn.trans_eq hs2
    (by dsimp [q3, q2, q1]; simp [simTapeWL_init, encRO, repS_zero, List.append_assoc]) hP
  refine ⟨4 + st1 + 2 + 4, G, wr', hwr'_bl, ?_, ?_⟩
  · dsimp only [evalP3Bound, M] at hle1 ⊢
    have hout3_len : out3.length ≤ 4 * (x.length + y.length) + 8 := by
      simp [out3, encRO_len, encBits_len]; omega
    have hmul : (M + 1) * (4 * (out3.length + 3 * M) + 16) ≤
        (M + 1) * (4 * ((4 * (x.length + y.length) + 8) + 3 * M) + 16) :=
      Nat.mul_le_mul_left _ (by omega)
    have hle1' : st1 ≤ (polyB c k (x.length + y.length) + 1) *
        (4 * ((4 * (x.length + y.length) + 8) + 3 * polyB c k (x.length + y.length)) + 16) :=
      Nat.le_trans hle1 hmul
    omega
  · exact RunsIn.cast
      (by simp [M, Lbot, encRO, repS_zero, List.flatMap_append, List.flatMap_cons, List.append_assoc])
      rfl hs3

def evalPreEnd (c k : Nat) : Nat :=
  evalPreP3End (evalPreP2End (evalPreP1End c k) k)

def evalPreProg (c k : Nat) : Program :=
  evalPrePart1 c k ++
  evalPrePart2 (evalPreP1End c k) k ++
  evalPrePart3 (evalPreP2End (evalPreP1End c k) k)

theorem evalPreProg_q_range (c k : Nat) :
    ∀ t ∈ evalPreProg c k, t.q < evalPreEnd c k ∧ t.q ≠ 1 ∧ t.q ≠ 2 := by
  intro t ht
  unfold evalPreProg at ht
  simp only [List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · have := evalPrePart1_q_range c k t ht
    simp only [evalPreEnd, evalPreP3End, evalPreP2End]; omega
  · have := evalPrePart2_q_range (evalPreP1End c k) k t ht
    have h9 : 9 ≤ evalPreP1End c k := by simp [evalPreP1End]; omega
    simp only [evalPreEnd, evalPreP3End]; omega
  · have := evalPrePart3_q_range (evalPreP2End (evalPreP1End c k) k) t ht
    have h9 : 9 ≤ evalPreP2End (evalPreP1End c k) k := by simp [evalPreP2End, evalPreP1End]; omega
    simp only [evalPreEnd]; omega

def evalPreBound (c k N : Nat) : Nat :=
  evalP1Bound c k N + evalP2Bound c k N + evalP3Bound c k N

theorem poly_evalPreBound (c k : Nat) : Poly (evalPreBound c k) := by
  unfold evalPreBound
  exact poly_add (poly_add (poly_evalP1Bound c k) (poly_evalP2Bound c k)) (poly_evalP3Bound c k)

theorem evalPreProg_run (c k : Nat) (x y : List Bool) :
    ∃ steps G xt1 yt1 wr1, blL wr1 ∧ steps ≤ evalPreBound c k (x.length + y.length) ∧
      RunsIn (evalPreProg c k) 0 (evalPreEnd c k) steps (initConfig x y)
        (wcfg (evalPreEnd c k) xt1 yt1
          (simTapeWL G 0 0 (padEnc x y (polyB c k (x.length + y.length))) [] (ofStr []))
          none (encWR (ofStr [] : Tape).cur (ofStr [] : Tape).right ++ wr1)) := by
  let sub := evalPreProg c k
  let sP1 := evalPreP1End c k
  let sP2 := evalPreP2End sP1 k
  obtain ⟨st1, mid, xt1, yt1, wr1, hmid_nb, hmid_len, hmid_bl, hwr1_bl, hle1, h1_raw⟩ := evalPrePart1_run c k x y
  have h1 := RunsIn.embed (full := sub)
    (p1 := []) (sub := evalPrePart1 c k)
    (p2 := evalPrePart2 sP1 k ++ evalPrePart3 sP2)
    (lo := 0) (hi := sP1) (lo' := 0) (hi' := evalPreEnd c k)
    (by unfold sub evalPreProg; dsimp only [sP1, sP2]; simp only [List.nil_append, List.append_assoc])
    (fun _ h => by simp at h) (by omega) (by dsimp [evalPreEnd, evalPreP3End, evalPreP2End, sP1]; omega) h1_raw
  obtain ⟨st2, wr2, hwr2_bl, hle2, h2_raw⟩ :=
    evalPrePart2_run sP1 c k x y mid hmid_nb hmid_len hmid_bl xt1 yt1 wr1 hwr1_bl
  have h2 := RunsIn.embed (full := sub)
    (p1 := evalPrePart1 c k) (sub := evalPrePart2 sP1 k) (p2 := evalPrePart3 sP2)
    (lo := sP1) (hi := sP2) (lo' := 0) (hi' := evalPreEnd c k)
    (by unfold sub evalPreProg; dsimp only [sP1, sP2]; try simp only [List.append_assoc])
    (fun u hu => by have := evalPrePart1_q_range c k u hu; dsimp [sP1]; omega)
    (by dsimp [sP1]; omega) (by dsimp [sP2, sP1, evalPreEnd, evalPreP3End]; omega) h2_raw
  obtain ⟨st3, G, wr3, hwr3_bl, hle3, h3_raw⟩ :=
    evalPrePart3_run sP2 c k x y mid xt1 yt1 wr2 hwr2_bl
  have h3 := RunsIn.embed (full := sub)
    (p1 := evalPrePart1 c k ++ evalPrePart2 sP1 k) (sub := evalPrePart3 sP2) (p2 := [])
    (lo := sP2) (hi := evalPreEnd c k) (lo' := 0) (hi' := evalPreEnd c k)
    (by unfold sub evalPreProg; dsimp only [sP1, sP2]; simp only [List.append_nil, List.append_assoc])
    (fun u hu => by
      simp only [List.mem_append] at hu
      rcases hu with hu | hu
      · have := evalPrePart1_q_range c k u hu; dsimp [sP2, evalPreP2End, sP1]; omega
      · have := evalPrePart2_q_range sP1 k u hu; dsimp [sP2]; omega)
    (by dsimp [sP2, sP1, evalPreP2End]; omega) (by dsimp [sP2, sP1, evalPreEnd]; omega) h3_raw
  have hs1 := RunsIn.trans h1 h2
  have hs2 := RunsIn.trans hs1 h3
  refine ⟨st1 + st2 + st3, G, xt1, yt1, wr3, hwr3_bl, ?_, hs2⟩
  dsimp only [evalPreBound]; omega

def evalPadProg (c k : Nat) (pL : Program) : Program :=
  evalPreProg c k ++ simWorkProg pL (evalPreEnd c k) 1 2

theorem evalPadProg_halt_1_2 (c k : Nat) (pL : Program) {cfg : Config} (hq : cfg.q = 1 ∨ cfg.q = 2) :
    Halted (evalPadProg c k pL) cfg := by
  apply firstMatch_none_forall_ne
  intro t ht
  simp only [evalPadProg, List.mem_append] at ht
  rcases ht with ht | ht
  · have := evalPreProg_q_range c k t ht
    omega
  · have := simWorkProg_q_range pL (evalPreEnd c k) 1 2 t ht
    have h9 : 9 ≤ evalPreEnd c k := by simp [evalPreEnd, evalPreP3End, evalPreP2End, evalPreP1End]
    omega

theorem poly_pow_of_poly {f : Nat → Nat} (hf : Poly f) (k : Nat) :
    Poly (fun n => (f n) ^ k) := by
  induction k with
  | zero => simpa using poly_const 1
  | succ k ih =>
      have hmul : (fun n => (f n) ^ (k + 1)) = (fun n => (f n) ^ k * f n) := by
        funext n; exact Nat.pow_succ _ _
      rw [hmul]
      exact poly_mul ih hf

theorem poly_comp_polyB {f : Nat → Nat} (hf : Poly f) (c k : Nat) :
    Poly (fun n => polyB c k (f n)) := by
  unfold polyB
  exact poly_add_const (poly_const_mul c (poly_pow_of_poly hf k)) c

theorem poly_simBound_of_poly {T W : Nat → Nat} (hT : Poly T) (hW : Poly W) :
    Poly (fun n => simBound (T n) (W n)) := by
  unfold simBound
  exact poly_mul (poly_add_const hT 1)
    (poly_add_const (poly_const_mul 64 (poly_add hW (poly_const_mul 4 hT))) 80)

theorem existsClosed_of_pvsNP (h : PvsNP) :
    ∀ (S : Rel) (c k : Nat), InP2R S →
      InP2R (fun x y => propBool (∃ z, z.length ≤ polyB c k (x.length + y.length) ∧ S x (y ++ z) = true)) := by
  intro S c k hS
  have hNP : InNP (L_pad S) := inNP_L_pad hS
  obtain ⟨pL, TL, hTL_poly, hTL_dec⟩ := h (L_pad S) hNP
  obtain ⟨cL, kL, hcL⟩ := hTL_poly
  let Wlen : Nat → Nat := fun N => 2 * N + polyB c k N + 4
  let TB_L : Nat → Nat := fun N => polyB cL kL (Wlen N)
  let Ttot : Nat → Nat := fun N => evalPreBound c k N + simBound (TB_L N) (Wlen N)
  have hWlen_poly : Poly Wlen :=
    poly_add_const (poly_add (poly_const_mul 2 poly_id) (poly_polyB c k)) 4
  have hTBL_poly : Poly TB_L := poly_comp_polyB hWlen_poly cL kL
  have hTtot_poly : Poly Ttot :=
    poly_add (poly_evalPreBound c k) (poly_simBound_of_poly hTBL_poly hWlen_poly)
  refine ⟨evalPadProg c k pL, Ttot, hTtot_poly, ?_⟩
  intro x y
  let N := x.length + y.length
  let M := polyB c k N
  let w := padEnc x y M
  have hw_len : w.length = Wlen N := by
    simp [w, padEnc_len, Wlen, N, M]; omega
  obtain ⟨st1, G, xt1, yt1, wr1, hwr1_bl, hle1, hrun1⟩ := evalPreProg_run c k x y
  have hrun1_emb := RunsIn.embed (full := evalPadProg c k pL)
    (p1 := []) (sub := evalPreProg c k) (p2 := simWorkProg pL (evalPreEnd c k) 1 2)
    (lo := 0) (hi := evalPreEnd c k) (lo' := 0) (hi' := evalPreEnd c k + numStates pL * simSlotW)
    (by simp [evalPadProg]) (fun _ h => by simp at h) (by omega) (by omega) hrun1
  have htL_dec := hTL_dec w []
  have htl_le : TL (w.length + ([] : List Bool).length) ≤ TB_L N := by
    simp only [List.length_nil, Nat.add_zero, hw_len]
    exact hcL (Wlen N)
  obtain ⟨r_tl, hr_tl⟩ := Nat.exists_eq_add_of_le htl_le
  have hTB_halt : Halted pL (run pL (TB_L N) (initConfig w [])) := by
    rw [hr_tl, run_cong_of_halted htL_dec.1 r_tl]; exact htL_dec.1
  have hTB_out : ((run pL (TB_L N) (initConfig w [])).q == 1) = L_pad S w := by
    rw [hr_tl, run_cong_of_halted htL_dec.1 r_tl]; exact htL_dec.2
  obtain ⟨st2, xD, yD, xR, yR, ws_end, wr2, _, hle2, hrun2⟩ :=
    simWorkProg_run pL (evalPreEnd c k) 1 2 (TB_L N) w [] hTB_halt xt1 yt1 G wr1 hwr1_bl
  have hrun2_emb := RunsIn.embed (full := evalPadProg c k pL)
    (p1 := evalPreProg c k) (sub := simWorkProg pL (evalPreEnd c k) 1 2) (p2 := [])
    (lo := evalPreEnd c k) (hi := evalPreEnd c k + numStates pL * simSlotW)
    (lo' := 0) (hi' := evalPreEnd c k + numStates pL * simSlotW)
    (by simp [evalPadProg])
    (fun t ht => (evalPreProg_q_range c k t ht).1)
    (by omega) (by omega) hrun2
  have htot := RunsIn.trans hrun1_emb (by simpa [stateEntry] using hrun2_emb)
  have hsum_le : st1 + st2 ≤ Ttot N := by
    have hle1' : st1 ≤ evalPreBound c k N := hle1
    dsimp only [Ttot]
    simp only [List.length_nil, Nat.add_zero, hw_len] at hle2
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum_le
  have hhalt_end : Halted (evalPadProg c k pL)
      (run (evalPadProg c k pL) (st1 + st2) (initConfig x y)) := by
    rw [htot.to_run]
    apply evalPadProg_halt_1_2
    split <;> simp
  have hpad_eq : L_pad S w = propBool (∃ z, z.length ≤ M ∧ S x (y ++ z) = true) := by
    unfold L_pad
    by_cases hE : ∃ z, z.length ≤ M ∧ S x (y ++ z) = true
    · have hE2 : ∃ x' y' m', w = padEnc x' y' m' ∧ ∃ z, z.length ≤ m' ∧ S x' (y' ++ z) = true :=
        ⟨x, y, M, rfl, hE⟩
      simp [propBool, hE, hE2]
    · have hE2 : ¬ ∃ x' y' m', w = padEnc x' y' m' ∧ ∃ z, z.length ≤ m' ∧ S x' (y' ++ z) = true := by
        rintro ⟨x', y', m', hw', hrem⟩
        have hinj := padEnc_inj hw'
        rcases hinj with ⟨rfl, rfl, rfl⟩
        exact hE hrem
      simp [propBool, hE, hE2]
  constructor
  · change Halted (evalPadProg c k pL) (run (evalPadProg c k pL) (Ttot N) (initConfig x y))
    rw [hr, run_cong_of_halted hhalt_end r]; exact hhalt_end
  · change ((run (evalPadProg c k pL) (Ttot N) (initConfig x y)).q == 1) =
        propBool (∃ z, z.length ≤ M ∧ S x (y ++ z) = true)
    rw [hr, run_cong_of_halted hhalt_end r, htot.to_run]
    simp only [wcfg]
    rw [← hpad_eq, ← hTB_out]
    cases hq1 : ((run pL (TB_L N) (initConfig w [])).q == 1)
    · have hneq : (run pL (TB_L N) (initConfig w [])).q ≠ 1 := by simpa [beq_iff_eq] using hq1
      simp [hneq]
    · have heq : (run pL (TB_L N) (initConfig w [])).q = 1 := beq_iff_eq.mp hq1
      simp [heq]

theorem phModelOfPvsNP (h : PvsNP) : PHModel where
  existsClosed := fun S c k hS =>
    ⟨fun x y => propBool (∃ z, z.length ≤ polyB c k (x.length + y.length) ∧ S x (y ++ z) = true),
     existsClosed_of_pvsNP h S c k hS,
     fun _ _ => propBool_true⟩
  blankY := blankY_proof

theorem ph_collapse_of_pvsNP (h : PvsNP) :
    ∀ k R, InPHs k R → InP (fun x => R x []) :=
  ph_collapse (phModelOfPvsNP h)

end PNPFrontier

#print axioms PNPFrontier.blankY_proof
#print axioms PNPFrontier.existsClosed_of_pvsNP
#print axioms PNPFrontier.ph_collapse_of_pvsNP

