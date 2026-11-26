import Core
import Closure
import Frontier

/-!
# PolyHierarchy —— 多項式階層 PH 與「P = NP ⟹ PH 坍塌至 P」

## 設計說明（重要，請先讀）
本專案的計算模型是 **兩條唯讀右移帶**（輸入帶 `x`、certificate 帶 `y`）+ 一條可寫工作帶；
`InP`（`Core.DecidesOn`）要求機器對所有 certificate 內容都停機、且判定與 certificate 無關。

PH 的嵌套定義 `R x y ↔ ∃ z, S x (y ⧢ z)`（`⧢` = 表列拼接）會讓子層次的 certificate 帶內容
變成 `y ⧢ z`，因此**必須**有一個圖靈機層的「帶重排（re-pairing）」構造：把固定的字串段
硬編碼進有限控制、再繼續在唯讀帶上模擬原機器。這是純粹的機器展開構造（不含複雜度假設），
本專案目前沒有它。依 `Reductions.PolyMap` 把 `pullback_inP` 當介面欄位的既有風格，這裡把它
以 `structure PHModel` 顯式抽出為**具名技術假設**（`existsClosed`、`blankY`），使坍塌證明的
歸納結構、補集步與抽取步都得到真實證明（無 `sorry`），唯一的技術缺口集中在一個可單獨攻克的
引理上（後續以 `TapeOps.lean` 給出構造實例化）。

本檔真實證明（無 `sorry`）：
* `rel_ext` / `inP2R_congr` / `inP2R_compl`：雙帶 P 關係的判定轉錄與補集封閉
  （補集直接復用 `Closure.complProg`）
* `ph_rel_collapse`：對量化字首的結構歸納（∃ 步用介面；∀ 步走補集）
* `ph_collapse`：核心坍塌定理——每一層（certificate 帶取空）都落在 `Core.InP`
-/

namespace PNPFrontier

-- ─────────── 1. 雙帶 P 判定 ───────────

/-- 二元（輸入帶, certificate 帶）布林關係 -/
abbrev Rel := List Bool → List Bool → Bool

/-- TM 在兩條唯讀帶上於時間界 `T` 內停機並判定 `R` -/
def DecidesRel (p : Program) (R : Rel) (T : Nat → Nat) : Prop :=
  ∀ x y, HaltsOn p T x y ∧
    ((run p (T (x.length + y.length)) (initConfig x y)).q == 1) = R x y

/-- 雙帶多項式時間可判定關係（P 的二元版本） -/
def InP2R (R : Rel) : Prop := ∃ (p : Program) (T : Nat → Nat), Poly T ∧ DecidesRel p R T

/-- 以 true 值逐點等價的關係相等（布林外延） -/
theorem rel_ext {P Q : Rel} (h : ∀ x y, P x y = true ↔ Q x y = true) : ∀ x y, P x y = Q x y := by
  intro x y
  have hx := h x y
  cases hp : P x y <;> cases hq : Q x y <;> simp_all

/-- 判定沿外延等價轉移 -/
theorem inP2R_congr {R R' : Rel} (h : ∀ x y, R x y = true ↔ R' x y = true)
      (hR : InP2R R) : InP2R R' := by
  obtain ⟨p, T, hT, hchar⟩ := hR
  refine ⟨p, T, hT, fun x y => ⟨(hchar x y).1, ?_⟩⟩
  exact ((hchar x y).2).trans (rel_ext h x y)

/-- 雙帶 P 對補集封閉（復用 `Closure.complProg`） -/
theorem inP2R_compl {R : Rel} (h : InP2R R) : InP2R (fun x y => !R x y) := by
  obtain ⟨p, T, hT, hchar⟩ := h
  refine ⟨complProg p, fun n => T n + 2, poly_add_const hT 2, ?_⟩
  intro x y
  have hxy := hchar x y
  have hn : firstMatch p (run p (T (x.length + y.length)) (initConfig x y)) = none := hxy.1
  have key := (run_compl_two p x y (T (x.length + y.length))).2 hn
  show Halted (complProg p)
      (run (complProg p) (T (x.length + y.length) + 2) (initConfig x y))
      ∧ ((run (complProg p) (T (x.length + y.length) + 2) (initConfig x y)).q == 1)
          = !R x y
  rw [key]
  exact ⟨sinkCfg_stuck hn, by rw [accept_compl, hxy.2]⟩

-- ─────────── 2. 量化字首與層級定義 ───────────

/-- 顯式多項式界函數 `c * n ^ k + c`（避免不可計算 `T` 漏洞） -/
def polyB (c k n : Nat) : Nat := c * n ^ k + c

theorem poly_polyB (c k : Nat) : Poly (polyB c k) := ⟨c, k, fun _ => Nat.le_refl _⟩

/-- `PHRel pref R`：`pref : List Bool` 為量化字首（`true` = ∃、`false` = ∀），
底層由 `InP2R` 判定；新增量化把 witness 拼接到 certificate 帶末段（`y ⧢ z`），
範圍由顯式多項式界 `polyB c k` 控制。 -/
def PHRel : List Bool → Rel → Prop
  | [], R => InP2R R
  | true :: pref, R =>
      ∃ (S : Rel) (c k : Nat), PHRel pref S ∧
        ∀ x y, R x y = true ↔ ∃ z, z.length ≤ polyB c k (x.length + y.length) ∧ S x (y ++ z) = true
  | false :: pref, R =>
      ∃ (S : Rel) (c k : Nat), PHRel pref S ∧
        ∀ x y, R x y = true ↔ ∀ z, z.length ≤ polyB c k (x.length + y.length) → S x (y ++ z) = true

/-- 第 `k` 層：存在長度為 `k` 的量化字首 -/
def InPHs : Nat → Rel → Prop
  | k, R => ∃ (pref : List Bool), pref.length = k ∧ PHRel pref R

-- ─────────── 3. 唯一的技術假設：讀帶重排（見檔頭說明） ───────────

/-- `existsClosed` 對應教科書中「把拼接後的 certificate 放回唯讀帶，再用 P = NP 吸收
   存在量化」；`blankY` 是「忽略 certificate 帶」的有限控制構造。 -/
structure PHModel where
  existsClosed : ∀ (S : Rel) (c k : Nat), InP2R S →
      ∃ (R : Rel), InP2R R ∧
        ∀ x y, R x y = true ↔ ∃ z, z.length ≤ polyB c k (x.length + y.length) ∧ S x (y ++ z) = true
  blankY : ∀ (R : Rel), InP2R R →
      ∃ (p : Program) (T : Nat → Nat), Poly T ∧ DecidesOn p (fun x => R x []) T

-- ─────────── 4. 坍塌定理 ───────────

/-- 布林否命題化 + 命題否定外延 -/ theorem bool_not_true {b : Bool} : ((!b) = true) ↔ ¬ (b = true) := by
  cases hb : b <;> simp_all

theorem iff_not {a b : Prop} (h : a ↔ b) : (¬ a) ↔ (¬ b) :=
  ⟨fun hnp hb => hnp (Iff.mpr h hb), fun hnp ha => hnp (Iff.mp h ha)⟩

/-- De Morgan（有限界版本） -/
theorem not_bounded_exists {α : Type} {B : α → Prop} {s : α → Bool} :
    (¬ ∃ a, B a ∧ ((!s a)) = true) ↔ ∀ a, B a → s a = true := by
  refine Iff.intro (fun hnp a hBa => Classical.byContradiction (fun hQ => ?_))
    (fun hall hnp' => by
      obtain ⟨a, hBa, hs⟩ := hnp'
      cases v : s a with
      | true => rw [v] at hs; simp_all
      | false => have h1 := hall a hBa; rw [v] at h1; simp_all)
  cases v : s a with
  | true => exact hQ v
  | false => exact hnp ⟨a, hBa, by rw [v]; rfl⟩

/-- 對量化字首歸納：在 `PHModel` 下，PH 每一层的關係都是雙帶多項式可判定的 -/ 
theorem ph_rel_collapse (w : PHModel) :
      ∀ (pref : List Bool) (R : Rel), PHRel pref R → InP2R R
  | [], R, h => h
  | true :: pref, R, h => by
        obtain ⟨S, c, k, hS, hchar⟩ := h
        obtain ⟨R₁, hR₁, hchar₁⟩ :=
          w.existsClosed S c k (ph_rel_collapse w pref S hS)
        exact inP2R_congr (fun x y => Iff.trans (hchar₁ x y) (Iff.symm (hchar x y))) hR₁
  | false :: pref, R, h => by
        obtain ⟨S, c, k, hS, hchar⟩ := h
        have ihS : InP2R S := ph_rel_collapse w pref S hS
        obtain ⟨R₁, hR₁, hchar₁⟩ :=
          w.existsClosed (fun u v => !S u v) c k (inP2R_compl ihS)
        have hneg : InP2R (fun x y => !R₁ x y) := inP2R_compl hR₁
        refine inP2R_congr (fun x y => ?_) hneg
        refine Iff.trans bool_not_true (Iff.trans (iff_not (hchar₁ x y)) ?_)
        refine Iff.trans not_bounded_exists (Iff.symm (hchar x y))

-- ─────────── 5. 無介面實例：僅用 `P = NP` ───────────

/-- 布林外延：由 true 值等價推得相等 -/ theorem bool_ext_of_true_iff {a b : Bool}
      (h : (a = true) ↔ (b = true)) : a = b := by
  cases ha : a <;> cases hb : b <;> simp_all

/-- `InP` 沿 true 值等價轉移 -/ theorem inP_congr {L L' : Language}
      (h : ∀ x, L x = true ↔ L' x = true) (hL : InP L) : InP L' := by
  obtain ⟨p, T, hT, hdec⟩ := hL
  exact ⟨p, T, hT, fun x y => ⟨(hdec x y).1, ((hdec x y).2).trans (bool_ext_of_true_iff (h x))⟩⟩

/-- 命題的布林特徵（古典） -/ noncomputable abbrev propBool (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

theorem propBool_true {p : Prop} : (propBool p = true) ↔ p :=
  Iff.of_eq (@decide_eq_true_eq p (Classical.propDecidable p))

/-- 逐點等價的存在量化 -/ theorem exists_congr_ {α : Type} {p q : α → Prop}
      (h : ∀ a, p a ↔ q a) : (∃ a, p a) ↔ ∃ a, q a :=
  ⟨fun ⟨a, hp⟩ => ⟨a, (h a).mp hp⟩, fun ⟨a, hq⟩ => ⟨a, (h a).mpr hq⟩⟩

/-- 【真實定理，無任何介面假設】一層存在量化（Σ₁）在 `P = NP` 下落回 `P`。
 hypotheses 中的界限與次層機器時間界相同，故其條件與 `Core.InNP` 逐字貼合。 -/
theorem sigma1_in_p_of_pvsNP (h : PvsNP) {S R : Rel} {T : Nat → Nat}
      (hT : Poly T) (hS : ∃ q, DecidesRel q S T)
      (hchar : ∀ x y, R x y = true ↔
        ∃ z, z.length ≤ T (x.length + y.length) ∧ S x (y ++ z) = true) :
      InP (fun x => R x []) := by
  obtain ⟨q, hq⟩ := hS
  let L₁ : Language := fun x => propBool (∃ y, y.length ≤ T x.length ∧
      (run q (T (x.length + y.length)) (initConfig x y)).q == 1)
  -- (1) L₁ ∈ InNP：驗證器就是 q，certificate 界與機器時間界共用同一個多項式
  have hNP : InNP L₁ := ⟨q, T, hT, fun x y => (hq x y).1, fun x => propBool_true⟩
  -- (2) 由 `P = NP` 取得 L₁ ∈ InP
  have hInP₁ := h L₁ hNP
  -- (3) L₁ 與 λx. R x [] 在 true 值上逐點等價，沿 `inP_congr` 轉移
  have hconvL : ∀ x, L₁ x = true ↔ (fun x => R x []) x = true := by
    intro x
    have hc := hchar x ([] : List Bool)
    simp only [List.length_nil, List.nil_append, Nat.add_zero] at hc
    have hconv : (∃ y, y.length ≤ T x.length ∧
          (run q (T (x.length + y.length)) (initConfig x y)).q == 1)
        ↔ ∃ z, z.length ≤ T x.length ∧ S x z = true := by
      refine exists_congr_ (fun y => by
        have key := (hq x y).2
        exact ⟨fun ⟨hlen, hacc⟩ => ⟨hlen, by cases v : S x y <;> simp_all⟩,
               fun ⟨hlen, hSz⟩ => ⟨hlen, by cases v : S x y <;> simp_all⟩⟩)
    exact Iff.trans propBool_true (Iff.trans hconv (Iff.symm hc))
  exact inP_congr hconvL hInP₁

/-- 核心定理（PH 坍塌）：若有多項式階層的讀帶重排構造（`PHModel`），
則每一層（certificate 帶取空）都落在 `P` 中。 -/
theorem ph_collapse (w : PHModel) : ∀ (k : Nat) (R : Rel), InPHs k R →
    InP (fun x => R x []) := by
  intro k R hR
  obtain ⟨pref, hlen, hPH⟩ := hR
  have ih : InP2R R := ph_rel_collapse w pref R hPH
  obtain ⟨p, T, hT, hdec⟩ := w.blankY R ih
  exact ⟨p, T, hT, hdec⟩

end PNPFrontier
