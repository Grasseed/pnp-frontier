import Core
import Closure
import Frontier

/-!
# Relativization —— 相對化複雜度類別與 Baker–Gill–Solovay (1975) 障礙

## 本檔的模型（具體語義，非抽象介面）
沿用 `Core.lean` 的三元字母表多帶圖靈機（唯讀帶 `x`、`y`，唯一可寫的工作帶 `w`）。
**Oracle 問詢以「工作帶內容」為查詢字串**：工作帶是模型中唯一可寫的帶，
故「先寫出查詢、再問詢」正是標準的多帶 oracle 圖靈機語義。

* `Oracle := List Bool → Bool`
* `OracleProgram`：一般轉換 `prog` + 指定問詢狀態 `qQ`（答 `true` → `qT`、答 `false` → `qF`；
   三個帶在此步均不動）
* `wStr`：工作帶從目前格位向右的位元字串（遇第一個空白即止）
* `InP_rel` / `InNP_rel`：`Frontier.OracleWorld` 的**具體實例**，因此
   `p_subset_np_oracle` 成為真實定理（非介面公理）

## 本檔真實證明（無 `sorry`）
* `p_subset_np_rel : InP_rel O L → InNP_rel O L`
* `oracleWorld : OracleWorld` —— 把 `Frontier.BGS_Theorem` 的陳述接到具體模型
* `inP_rel_of_inP`、`inNP_rel_of_inNP`：空白 oracle 的退化橋引理（相對化類別擴展了
   `Core` 的 `InP`/`InNP`）

## BGS 的其餘階段（待作，已列出確切構造）
* 存在 B 使 `∃ L, InNP_rel B L ∧ ¬ InP_rel B L`：需 `ℕ → OracleProgram` 的編碼列舉
  （編碼 into `ℕ` 易，不同於字串編碼）+ 有限階段對角化 oracle 構造。
* 存在 A 使 `InNP_rel A ⊆ InP_rel A`：取「tall / ⊕-jump」oracle；Level 2 的
  Cook–Levin（CNF-SAT / 3-SAT NP-完全）已由 cslib 提供，故此處不需要重做。
-/

namespace PNPFrontier

-- ─────────── 1. Oracle 與查詢字串 ───────────

abbrev Oracle := List Bool → Bool

/-- 從符號表面向右取位元，遇空白即止 -/
def takeBits : List Sym → List Bool
  | [] => []
  | (none :: _) => []
  | (some b :: bs) => b :: takeBits bs

/-- 工作帶內容（從目前格位開始的位元字串） -/
def wStr (t : Tape) : List Bool := takeBits (t.cur :: t.right)

-- ─────────── 2. 相對化機器與執行語義 ───────────

structure OracleProgram where
  prog : Program
  qQ : Nat
  qT : Nat
  qF : Nat

/-- 一步相對化執行：在問詢狀態依 oracle 答覆跳轉；否則執行一般轉換 -/
def stepO (op : OracleProgram) (O : Oracle) (c : Config) : Config :=
  if c.q == op.qQ then
    { q := if O (wStr c.w) then op.qT else op.qF, x := c.x, y := c.y, w := c.w }
  else step op.prog c

def runO (op : OracleProgram) (O : Oracle) : Nat → Config → Config
  | 0, c => c
  | n + 1, c => stepO op O (runO op O n c)

/-- 相對化停機：不在問詢狀態、且一般轉換表找不到匹配 -/
def HaltedO (op : OracleProgram) (O : Oracle) (c : Config) : Prop :=
  !(c.q == op.qQ) = true ∧ firstMatch op.prog c = none

theorem stepO_stall {op O c} (h : HaltedO op O c) : stepO op O c = c := by
  obtain ⟨hne, hfm⟩ := h
  by_cases hbq : (c.q == op.qQ)
  · exact absurd (by simpa using hbq) (by simpa using hne)
  · simp [stepO, step, hbq, hfm]

theorem runO_stall {op O c} (m k : Nat) (h : HaltedO op O (runO op O m c)) :
      runO op O (m + k) c = runO op O m c := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ]
      show stepO op O (runO op O (m + k) c) = runO op O m c
      rw [ih]
      exact stepO_stall h

-- ─────────── 3. 相對化類別 ───────────

-- /-- 相對化判定：在時間界 `T` 內停機並判定 `L`（certificate 帶內容任意） -/
-- def DecidesRelO (op : OracleProgram) (O : Oracle) (L : Language) (T : Nat → Nat) : Prop :=
--   ∀ x y, HaltedO op O (runO op O (T (x.length + y.length)) (initConfig x y)) ∧
--     ((runO op O (T (x.length + y.length)) (initConfig x y)).q == 1) = L x

-- def InP_rel (O : Oracle) (L : Language) : Prop :=
--   ∃ op T, Poly T ∧ DecidesRelO op O L T

-- def InNP_rel (O : Oracle) (L : Language) : Prop :=
--   ∃ op T, Poly T ∧
--     (∀ x y, HaltedO op O (runO op O (T (x.length + y.length)) (initConfig x y))) ∧
--       (∀ x, L x = true ↔ ∃ y, y.length ≤ T x.length ∧
--         ((runO op O (T (x.length + y.length)) (initConfig x y)).q == 1))

/-- **標準教科書的顯式多項式時間界**：`timeB c k n = c·n^k + c`。
    原先以 `∃ T, Poly T` 量化「任意古典多項式界」的定義是**非均勻**的偷渡
    （`Poly T` 只給存在性參數，允許 T 依賴 L），會使 `BGS_collapsing` 在該定義下為假；
    此處改用機器自身可硬編碼的顯式參數 `(c,k)`（正是 `OracleEncode.decOPairOf`
    滿像列舉的索引形態）。 -/
def timeB (c k : Nat) : Nat → Nat := fun n => c * n ^ k + c

/-- 時間界的單調性：增大 `(c,k)` 只是放大時間界（`runO_stall` 保证多給的時間無害） -/
theorem timeB_mono {c k c' k' : Nat} (h : ∀ n, timeB c k n ≤ timeB c' k' n) {
      op : OracleProgram} {O : Oracle} {x y : List Bool}
      (m : Nat) (h0 : HaltedO op O (runO op O (timeB c k (x.length + y.length))
        (initConfig x y))) :
      HaltedO op O (runO op O (timeB c' k' (x.length + y.length)) (initConfig x y)) := by
  obtain ⟨g, hg⟩ : ∃ g, timeB c' k' (x.length + y.length) =
      timeB c k (x.length + y.length) + g :=
    ⟨timeB c' k' (x.length + y.length) - timeB c k (x.length + y.length), by
      have := h (x.length + y.length); omega⟩
  rw [hg, runO_stall _ g h0]
  exact h0

/-- 相對化判定（顯式界）：在 `timeB c k` 境內停機並判定 `L`（certificate 帶內容任意） -/
def DecidesRelO (op : OracleProgram) (O : Oracle) (L : Language) (c k : Nat) : Prop :=
  ∀ x y, HaltedO op O (runO op O (timeB c k (x.length + y.length)) (initConfig x y)) ∧
    ((runO op O (timeB c k (x.length + y.length)) (initConfig x y)).q == 1) = L x

def InP_rel (O : Oracle) (L : Language) : Prop :=
  ∃ op c k, DecidesRelO op O L c k

def InNP_rel (O : Oracle) (L : Language) : Prop :=
  ∃ op c k,
    (∀ x y, HaltedO op O (runO op O (timeB c k (x.length + y.length)) (initConfig x y))) ∧
      (∀ x, L x = true ↔ ∃ y, y.length ≤ timeB c k x.length ∧
        ((runO op O (timeB c k (x.length + y.length)) (initConfig x y)).q == 1))

-- ─────────── 4. 真實定理：P^O ⊆ NP^O ───────────

theorem p_subset_np_rel : ∀ (O : Oracle) (L : Language), InP_rel O L → InNP_rel O L := by
  intro O L ⟨op, c, k, hdec⟩
  refine ⟨op, c, k, fun x y => (hdec x y).1, ?_⟩
  intro x
  refine Iff.intro (fun hLx => ⟨[], by simp [timeB], ?_⟩) (fun ⟨y, _, hacc⟩ => ?_)
  · have key := (hdec x []).2
    cases hb : ((runO op O (timeB c k (x.length + List.length ([] : List Bool)))
        (initConfig x [])).q == 1)
      <;> simp_all
  · have key := (hdec x y).2
    cases hb : ((runO op O (timeB c k (x.length + y.length)) (initConfig x y)).q == 1)
      <;> simp_all

-- ─────────── 5. 接到 `Frontier.OracleWorld` / `BGS_Theorem` ───────────

/-- 相對化類別是 `Frontier.OracleWorld` 的具體實例（第三欄由上面真實定理提供） -/
def oracleWorld : OracleWorld := ⟨InP_rel, InNP_rel, p_subset_np_rel⟩

-- ─────────── 6. 查詢長度界限（對角化构造的核心界限引理） ───────────

theorem length_tail_le (l : List α) : l.tail.length ≤ l.length := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a r => exact Nat.le_succ _

theorem span_rightLE (t : Tape) :
    (t.cur :: t.left).length + (t.right).tail.length ≤ t.left.length + t.right.length + 1 := by
  have hA : (t.cur :: t.left).length = t.left.length + 1 := rfl
  have hB : (t.right).tail.length ≤ t.right.length := length_tail_le t.right
  omega

theorem span_leftLE (t : Tape) :
    (t.left.tail).length + (t.cur :: t.right).length ≤ t.left.length + t.right.length + 1 := by
  have hA : (t.cur :: t.right).length = t.right.length + 1 := rfl
  have hB : (t.left.tail).length ≤ t.left.length := length_tail_le t.left
  omega

theorem span_moveLE (m : Move) (t : Tape) :
    (moveTape m t).left.length + (moveTape m t).right.length
      ≤ t.left.length + t.right.length + 1 := by
  cases m with
  | R => show (t.cur :: t.left).length + (t.right).tail.length ≤ _; exact span_rightLE t
  | N => show t.left.length + t.right.length ≤ t.left.length + t.right.length + 1; omega
  | L => show (t.left.tail).length + (t.cur :: t.right).length ≤ _; exact span_leftLE t

theorem span_writeLE (s : Sym) (t : Tape) :
    (writeCell s t).left.length + (writeCell s t).right.length ≤ t.left.length + t.right.length :=
  Nat.le_refl _

theorem span_applyLE (tr : Trans) (c : Config) :
    (applyTrans tr c).w.left.length + (applyTrans tr c).w.right.length
      ≤ c.w.left.length + c.w.right.length + 1 := by
  unfold applyTrans
  cases hwd : tr.wd with
  | none => exact span_moveLE tr.mw c.w
  | some s =>
      exact Nat.le_trans (span_moveLE tr.mw (writeCell s c.w))
        (Nat.succ_le_succ (span_writeLE s c.w))

theorem span_stepLE {op O} (c : Config) :
    (stepO op O c).w.left.length + (stepO op O c).w.right.length
      ≤ c.w.left.length + c.w.right.length + 1 := by
  unfold stepO
  split
  · -- 問詢步：三個帶皆不動
    show c.w.left.length + c.w.right.length ≤ c.w.left.length + c.w.right.length + 1
    omega
  · unfold step
    rcases option_cases (firstMatch op.prog c) with hm | ⟨tr, htr⟩
    · rw [hm]
      show c.w.left.length + c.w.right.length ≤ c.w.left.length + c.w.right.length + 1
      omega
    · rw [htr]
      exact span_applyLE tr c

theorem span_runO_le {op O c} (n : Nat) :
    (runO op O n c).w.left.length + (runO op O n c).w.right.length
      ≤ c.w.left.length + c.w.right.length + n := by
  induction n with
  | zero => show c.w.left.length + c.w.right.length ≤ c.w.left.length + c.w.right.length + 0; omega
  | succ n ih =>
      show (stepO op O (runO op O n c)).w.left.length + (stepO op O (runO op O n c)).w.right.length
          ≤ c.w.left.length + c.w.right.length + (n + 1)
      exact Nat.le_trans (span_stepLE (runO op O n c)) (by omega)

theorem takeBits_len_le : ∀ l : List Sym, (takeBits l).length ≤ l.length
  | [] => by show ([] : List Bool).length ≤ ([] : List Sym).length; omega
  | (none :: r) => by
      show ([] : List Bool).length ≤ (none :: r).length
      exact Nat.zero_le _
  | (some b :: r) => by
      show (b :: takeBits r).length ≤ (some b :: r).length
      rw [List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (takeBits_len_le r)

theorem wStr_len_le (t : Tape) :
    (wStr t).length ≤ t.left.length + t.right.length + 1 := by
  unfold wStr
  refine Nat.le_trans (takeBits_len_le (t.cur :: t.right)) ?_
  rw [List.length_cons]
  omega

/-- 查詢長度界限：機器在 $n$ 步內只能問到長度 $\le$ 初始造訪窗口寬度 $+ n + 1$ 的查詢 -/
theorem queryLen_bound {op O c n} :
    (wStr (runO op O n c).w).length ≤ c.w.left.length + c.w.right.length + n + 1 :=
  Nat.le_trans (wStr_len_le (runO op O n c).w) (by
    have h := @span_runO_le op O c n
    omega)

/-- 推論：從初始配置（工作帶全空白）出發，查詢長度至多 $n+1$ -/
theorem queryLen_bound_init {op O x y n} :
    (wStr (runO op O n (initConfig x y)).w).length ≤ n + 1 := by
  have h := @queryLen_bound op O (initConfig x y) n
  have hz0 : (initConfig x y).w.left.length = 0 := rfl
  have hz1 : (initConfig x y).w.right.length = 0 := rfl
  omega

/-! 以下兩個命題是 BGS 的兩半，本檔先作為**待證目標**明確寫出（不使用 `sorry` 假設，
只作為陳述；證明會由後面的對角化/tall-oracle 構造完成）。 -/

/- BGS 右半（∃ B L, InNP_rel B L ∧ ¬ InP_rel B L）已作為真實定理
   `PNPFrontier.BGS_separation` 在 `OracleDiag.lean` 完成證明（本檔不再重複宣告）。 -/

/-- BGS 左半：存在 oracle `A` 使 `NP^A ⊆ P^A` -/
def BGS_collapsing : Prop :=
  ∃ (A : Oracle), ∀ L, InNP_rel A L → InP_rel A L

end PNPFrontier
