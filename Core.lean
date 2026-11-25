set_option linter.unusedSimpArgs false
/-!
# Core —— 計算模型、時間界與基礎複雜度類別（純 Lean 4 Core，零 mathlib）

## 計算模型
確定性 off-line 多磁帶圖靈機：
* 三元磁帶字母表 `Sym := Option Bool`（`none` = 空白符號 `␣`，`some b` = 輸入位元 `b`）
* 唯讀輸入磁帶 `x`（主輸入，單向右移，讀到 `none` 即知輸入結束）
* 唯讀輸入磁帶 `y`（certificate，單向右移，讀到 `none` 即知結束）
* 可寫雙向工作磁帶 `w`（初始全空白）
* 有限控制 `q : Nat`：狀態 `0` = 起始、`1` = 接受；轉換表找不到匹配即停機
-/

namespace PNPFrontier

-- ───────────────────────── 符號、磁帶與移動 ─────────────────────────

abbrev Sym := Option Bool
abbrev Language := List Bool → Bool

inductive Move where
  | R | N | L
  deriving DecidableEq

structure Tape where
  left : List Sym
  cur : Sym
  right : List Sym

def hd (l : List Sym) : Sym :=
  match l with
  | s :: _ => s
  | [] => none

def ofStr (s : List Bool) : Tape :=
  match s with
  | [] => { left := [], cur := none, right := [] }
  | b :: bs => { left := [], cur := some b, right := bs.map some }

def rightMove (t : Tape) : Tape :=
  { left := t.cur :: t.left, cur := hd t.right, right := t.right.tail }

def leftMove (t : Tape) : Tape :=
  { right := t.cur :: t.right, cur := hd t.left, left := t.left.tail }

def writeCell (s : Sym) (t : Tape) : Tape :=
  { left := t.left, cur := s, right := t.right }

def moveTape (m : Move) (t : Tape) : Tape :=
  match m with
  | Move.R => rightMove t
  | Move.N => t
  | Move.L => leftMove t

-- ───────────────────────── 狀態轉換與執行 ─────────────────────────

structure Trans where
  q : Nat
  a : Option Sym
  b : Option Sym
  d : Option Sym
  q' : Nat
  mx : Bool
  my : Bool
  mw : Move
  wd : Option Sym

abbrev Program := List Trans

structure Config where
  q : Nat
  x : Tape
  y : Tape
  w : Tape

def initConfig (x y : List Bool) : Config :=
  { q := 0, x := ofStr x, y := ofStr y, w := ofStr [] }

def optMatch (o : Option Sym) (s : Sym) : Bool :=
  match o with
  | none => true
  | some expected => expected == s

def enabled (tr : Trans) (c : Config) : Bool :=
  tr.q == c.q && optMatch tr.a c.x.cur && optMatch tr.b c.y.cur &&
    optMatch tr.d c.w.cur

def firstMatch : Program → Config → Option Trans
  | [], _ => none
  | tr :: rest, c => match enabled tr c with
    | true => some tr
    | false => firstMatch rest c

theorem fm_nil (c) : firstMatch [] c = none := rfl

theorem fm_cons (tr rest c) : firstMatch (tr :: rest) c =
    (match enabled tr c with | true => some tr | false => firstMatch rest c) := rfl

theorem firstMatch_pos (tr rest c) (hb : enabled tr c = true) :
    firstMatch (tr :: rest) c = some tr := by simp [firstMatch, hb]

theorem firstMatch_neg (tr rest c) (hb : enabled tr c = false) :
    firstMatch (tr :: rest) c = firstMatch rest c := by simp [firstMatch, hb]

def applyTrans (tr : Trans) (c : Config) : Config :=
  { q := tr.q'
    x := if tr.mx then rightMove c.x else c.x
    y := if tr.my then rightMove c.y else c.y
    w := moveTape tr.mw (match tr.wd with
      | none => c.w
      | some s => writeCell s c.w) }

def step (p : Program) (c : Config) : Config :=
  match firstMatch p c with
  | some tr => applyTrans tr c
  | none => c

def run (p : Program) : Nat → Config → Config
  | 0, c => c
  | n + 1, c => step p (run p n c)

def Halted (p : Program) (c : Config) : Prop := firstMatch p c = none

def Accept (c : Config) : Bool := c.q == 1

-- ───────────────────────── 時間界：Poly 與 Exp ─────────────────────────

def Poly (T : Nat → Nat) : Prop := ∃ c k, ∀ n, T n ≤ c * n ^ k + c

def Exp (T : Nat → Nat) : Prop := ∃ c k, ∀ n, T n ≤ 2 ^ (c * n ^ k + c)

theorem poly_const (m : Nat) : Poly (fun _ => m) :=
  ⟨m, 0, fun _ => by simp⟩

theorem poly_add_const {T : Nat → Nat} (hT : Poly T) (m : Nat) : Poly (fun n => T n + m) := by
  obtain ⟨c, k, hc⟩ := hT
  refine ⟨c + m, k, fun n => ?_⟩
  dsimp only
  have h1 := hc n
  have h2 : c * n ^ k ≤ (c + m) * n ^ k := Nat.mul_le_mul_right (n ^ k) (Nat.le_add_right c m)
  omega

theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

theorem poly_le_exp {T : Nat → Nat} (hT : Poly T) : Exp T := by
  obtain ⟨c, k, hc⟩ := hT
  exact ⟨c, k, fun n => Nat.le_trans (hc n) (nat_le_two_pow _)⟩

theorem poly_comp {T1 T2 : Nat → Nat} (h1 : Poly T1) (h2 : Poly T2) :
    Poly (fun n => T1 (T2 n)) := by
  obtain ⟨c1, k1, hc1⟩ := h1
  obtain ⟨c2, k2, hc2⟩ := h2
  let C := c1 * (2 * c2) ^ k1 + c1
  refine ⟨C, k2 * k1, fun n => ?_⟩
  dsimp only
  cases n with
  | zero =>
    have h0 : T2 0 ≤ 2 * c2 := by
      have := hc2 0
      cases k2 with
      | zero => simp at this; omega
      | succ _ => simp [Nat.zero_pow (Nat.succ_pos _)] at this; omega
    have hp : (T2 0) ^ k1 ≤ (2 * c2) ^ k1 := Nat.pow_le_pow_left h0 k1
    have h1' : T1 (T2 0) ≤ c1 * (2 * c2) ^ k1 + c1 :=
      Nat.le_trans (hc1 (T2 0)) (Nat.add_le_add_right (Nat.mul_le_mul_left c1 hp) c1)
    omega
  | succ m =>
    have hpos : 1 ≤ (m + 1) ^ k2 := Nat.one_le_pow k2 (m + 1) (Nat.succ_pos m)
    have ht2 : T2 (m + 1) ≤ (2 * c2) * (m + 1) ^ k2 := by
      have := hc2 (m + 1)
      have hc2_le : c2 ≤ c2 * (m + 1) ^ k2 := by
        simpa using Nat.mul_le_mul_left c2 hpos
      have hmul : 2 * c2 * (m + 1) ^ k2 = c2 * (m + 1) ^ k2 + c2 * (m + 1) ^ k2 := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have hpow : (T2 (m + 1)) ^ k1 ≤ (2 * c2) ^ k1 * (m + 1) ^ (k2 * k1) := by
      calc (T2 (m + 1)) ^ k1
          ≤ ((2 * c2) * (m + 1) ^ k2) ^ k1 := Nat.pow_le_pow_left ht2 k1
        _ = (2 * c2) ^ k1 * ((m + 1) ^ k2) ^ k1 := Nat.mul_pow _ _ _
        _ = (2 * c2) ^ k1 * (m + 1) ^ (k2 * k1) := by rw [Nat.pow_mul]
    have h1' : T1 (T2 (m + 1)) ≤ c1 * (2 * c2) ^ k1 * (m + 1) ^ (k2 * k1) + c1 := by
      have := hc1 (T2 (m + 1))
      have hm := Nat.mul_le_mul_left c1 hpow
      rw [← Nat.mul_assoc] at hm
      omega
    have hC_mul : c1 * (2 * c2) ^ k1 * (m + 1) ^ (k2 * k1) ≤ C * (m + 1) ^ (k2 * k1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ c1)
    have hc1_le_C : c1 ≤ C := Nat.le_add_left c1 _
    omega

-- ───────────────────────── 複雜度類別定義 ─────────────────────────

def HaltsOn (p : Program) (T : Nat → Nat) (x y : List Bool) : Prop :=
  Halted p (run p (T (x.length + y.length)) (initConfig x y))

def DecidesOn (p : Program) (L : Language) (T : Nat → Nat) : Prop :=
  ∀ x y, HaltsOn p T x y ∧
    ((run p (T (x.length + y.length)) (initConfig x y)).q == 1) = L x

def InP (L : Language) : Prop :=
  ∃ (p : Program) (T : Nat → Nat), Poly T ∧ DecidesOn p L T

def InNP (L : Language) : Prop :=
  ∃ (p : Program) (T : Nat → Nat), Poly T ∧
    (∀ x y, HaltsOn p T x y) ∧
      (∀ x, L x = true ↔ ∃ y, y.length ≤ T x.length ∧
        (run p (T (x.length + y.length)) (initConfig x y)).q == 1)

def InCoNP (L : Language) : Prop := InNP (fun x => !L x)

def InEXP (L : Language) : Prop :=
  ∃ (p : Program) (T : Nat → Nat), Exp T ∧ DecidesOn p L T

def PvsNP : Prop := ∀ L, InNP L → InP L

-- ───────────────────────── 停機穩定性與單調性 ─────────────────────────

theorem step_eq_of_halted {p c} (h : Halted p c) : step p c = c := by
  have h2 : firstMatch p c = none := h
  unfold step
  rw [h2]

theorem run_eq_of_halted {p c} (h : Halted p c) : ∀ n : Nat, run p n c = c := by
  intro n
  induction n with
  | zero => rfl
  | succ _ ih => rw [run, ih, step_eq_of_halted h]

theorem run_add (p m n c) : run p (m + n) c = run p n (run p m c) := by
  induction n with
  | zero => simp [run]
  | succ _ ih => rw [Nat.add_succ, run, ih, run]

theorem run_cong_of_halted {p m c} (h : Halted p (run p m c)) :
    ∀ n : Nat, run p (m + n) c = run p m c := by
  intro n
  rw [run_add, run_eq_of_halted (c := run p m c) h n]

theorem haltsOn_mono {p T T'} (hle : ∀ n, T n ≤ T' n) (hp : ∀ x y, HaltsOn p T x y) :
    ∀ x y, HaltsOn p T' x y := by
  intro x y
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (hle (x.length + y.length))
  show Halted p (run p (T' (x.length + y.length)) (initConfig x y))
  rw [hn, run_cong_of_halted (hp x y) n]
  exact hp x y

theorem decidesOn_mono {p L T T'} (hle : ∀ n, T n ≤ T' n) (hd : DecidesOn p L T) :
    DecidesOn p L T' := by
  intro x y
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (hle (x.length + y.length))
  have hxy := hd x y
  refine ⟨?_, ?_⟩
  · show Halted p (run p (T' (x.length + y.length)) (initConfig x y))
    rw [hn, run_cong_of_halted hxy.1 n]
    exact hxy.1
  · show ((run p (T' (x.length + y.length)) (initConfig x y)).q == 1) = L x
    rw [hn, run_cong_of_halted hxy.1 n]
    exact hxy.2

-- ───────────────────────── 基礎包含與非退化性 ─────────────────────────

theorem p_subset_np : ∀ L, InP L → InNP L := by
  intro L ⟨p, T, hT, h⟩
  refine ⟨p, T, hT, fun x y => (h x y).1, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ⟨[], Nat.zero_le _, by rw [(h x []).2]; exact hx⟩
  · rintro ⟨y, _, hy⟩
    rw [← (h x y).2]
    exact hy

theorem p_subset_exp : ∀ L, InP L → InEXP L := by
  intro L ⟨p, T, hT, h⟩
  exact ⟨p, T, poly_le_exp hT, h⟩

theorem inP_false : InP (fun _ => false) :=
  ⟨[], fun _ => 0, poly_const 0,
    fun _ _ => ⟨by simp [HaltsOn, Halted, firstMatch, run],
      by simp [HaltsOn, Halted, firstMatch, run, initConfig]⟩⟩

def acceptProg : Program :=
  [{ q := 0, a := none, b := none, d := none, q' := 1, mx := false, my := false,
     mw := Move.N, wd := none }]

theorem inP_true : InP (fun _ => true) := by
  refine ⟨acceptProg, fun _ => 1, poly_const 1, fun _ _ => ⟨?_, ?_⟩⟩
  · simp [HaltsOn, Halted, firstMatch, step, run, acceptProg, enabled, optMatch,
      initConfig, applyTrans, moveTape]
  · simp [HaltsOn, Halted, firstMatch, step, run, acceptProg, enabled, optMatch,
      initConfig, applyTrans, moveTape]

def isEmptyProg : Program :=
  [{ q := 0, a := some none, b := none, d := none, q' := 1, mx := false, my := false,
     mw := Move.N, wd := none }]

theorem inP_isEmpty : InP (fun x => x.isEmpty) := by
  refine ⟨isEmptyProg, fun _ => 1, poly_const 1, fun x _ => ?_⟩
  cases x with
  | nil =>
    constructor <;>
      simp [HaltsOn, Halted, firstMatch, step, run, isEmptyProg, enabled, optMatch,
        initConfig, ofStr, applyTrans, moveTape]
  | cons _ _ =>
    constructor <;>
      simp [HaltsOn, Halted, firstMatch, step, run, isEmptyProg, enabled, optMatch,
        initConfig, ofStr, applyTrans, moveTape]

end PNPFrontier
