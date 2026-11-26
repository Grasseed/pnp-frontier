import Core
import Closure
import Frontier
import Relativization
import OracleEncode
import FinCount

/-!
# OracleDiag —— 對角化 oracle：`BGS_separation : ∃ B L, InNP_rel B L ∧ ¬ InP_rel B L`

## 構造（Baker–Gill–Solovay 1975 的標準對角化）
階段 `s` 對第 `s` 台機器（含多項式界參數）對角化。函數 `n : Nat → Nat` 為階段長度，
嚴格遞增且增長極快，使得：

* (計數) `cond_run.length < 2^{n s}`（`cond_run` = 階段執行中記錄下来的查詢字串集合）；
* (界) 階段 s 的查詢長度 ≤ `fuel s + 1 < n (s+1)`，故之後的階段都不會動到這些字串的值。

階段規則：以 `valOf (condOf s)` 執行機器於輸入 `ones (n s)`；
* 接受 ⇒ 不添加任何內容（該長度層的所有字串在極限 oracle 中仍為 `false`
  ——因為之後的階段只在 `n s' ≠ n s` 的長度上赋值）⇒ `L (1^{n s}) = false`；
* 拒絕 ⇒ 取一個長度 `n s`、既未決策也没被查詢過的新字串 `w*`，令 `B w* := true`
  ⇒ `L (1^{n s}) = true`。

`diagOracle x := valOf (condOf (x.length + 1)) x`；穩定性引理證明所有更早鎖定的值永久保持。
-/

namespace PNPFrontier

-- ═════════════ 1. 算術界 ═════════════

theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega

theorem pow_le_pow_right {a m n : Nat} (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [Nat.pow_add]
  have key : a ^ m * 1 ≤ a ^ m * a ^ k := Nat.mul_le_mul_left (a ^ m) (Nat.one_le_pow k a ha)
  have hcast : a ^ m * 1 ≤ a ^ m * a ^ k → a ^ m ≤ a ^ m * a ^ k := by
    intro h
    rw [Nat.mul_one] at h
    exact h
  exact hcast key

theorem pow_lt_pow_right {a m n : Nat} (ha : 1 < a) (hmn : m < n) : a ^ m < a ^ n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + t + 1 := ⟨n - m - 1, by omega⟩
  rw [Nat.pow_succ]
  have hmono : a ^ m ≤ a ^ (m + t) := pow_le_pow_right (Nat.le_of_lt ha) (by omega)
  have hlt : a ^ (m + t) < a ^ (m + t) * a := by
    calc a ^ (m + t) = a ^ (m + t) * 1 := (Nat.mul_one _).symm
      _ < a ^ (m + t) * a := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (Nat.le_of_lt ha))
  exact Nat.lt_of_le_of_lt hmono hlt

theorem expand_sq (H : Nat) : (H + 1) * (H + 1) = H * H + (H + H) + 1 := by
  have h1 : (H + 1) * (H + 1) = (H + 1) * H + (H + 1) * 1 := by rw [Nat.mul_add]
  have h2 : (H + 1) * H = H * H + 1 * H := by rw [Nat.add_mul]
  have h3 : 1 * H = H := Nat.one_mul _
  have h4 : (H + 1) * 1 = H + 1 := Nat.mul_one _
  rw [h1, h2, h3, h4]
  omega

theorem lin_gen : ∀ (t : Nat), 2 * t + 19 < 2 ^ (t + 6) := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
      have hshift : (t + 1) + 6 = t + 6 + 1 := by omega
      rw [hshift, Nat.pow_succ, Nat.mul_two]
      have hp1 : 1 ≤ 2 ^ (t + 6) := Nat.one_le_pow (t + 6) 2 (by omega)
      omega

theorem poly_exp_shift : ∀ (t : Nat), (t + 6) * (t + 6) + 2 * (t + 6) + 4 < 2 ^ (t + 6) := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
      have hshift : (t + 1) + 6 = t + 6 + 1 := by omega
      rw [hshift, Nat.pow_succ, Nat.mul_two]
      rw [show (t + 6 + 1) * (t + 6 + 1) = (t + 6) * (t + 6) + ((t + 6) + (t + 6)) + 1
            from expand_sq (t + 6)]
      have hlin := lin_gen t
      have hp1 : 1 ≤ 2 ^ (t + 6) := Nat.one_le_pow (t + 6) 2 (by omega)
      omega

theorem poly_exp_lt (H : Nat) (h8 : 8 ≤ H) : H * H + 2 * H + 4 < 2 ^ H := by
  have ht : H = (H - 6) + 6 := by omega
  rw [ht]
  exact poly_exp_shift (H - 6)

/-- 階段長度選取的核心不等式 -/
theorem arith_bound (c k B H : Nat) (hH : 2 * c + 2 * k + 2 * B + 10 ≤ H) :
      c * (2 ^ H) ^ k + c + B + 2 < 2 ^ (2 ^ H) := by
  have hc : c ≤ H := by omega
  have hk : k ≤ H := by omega
  have hB : B ≤ H := by omega
  have h8 : 8 ≤ H := by omega
  have hkey : H * H + 2 * H + 4 < 2 ^ H := poly_exp_lt H h8
  have h1 : (2 ^ H) ^ k = 2 ^ (H * k) := by rw [← Nat.pow_mul]
  rw [h1]
  have hltH : H < 2 ^ H := lt_two_pow H
  have h4 : c * 2 ^ (H * k) ≤ H * 2 ^ (H * k) := Nat.mul_le_mul hc (Nat.le_refl _)
  have h5 : H * 2 ^ (H * k) ≤ 2 ^ H * 2 ^ (H * k) := Nat.mul_le_mul (Nat.le_of_lt hltH) (Nat.le_refl _)
  have h6 : 2 ^ H * 2 ^ (H * k) = 2 ^ (H + H * k) := by rw [← Nat.pow_add]
  have h4' : c * 2 ^ (H * k) ≤ 2 ^ (H + H * k) := by rw [← h6]; exact Nat.le_trans h4 h5
  have hHk : H * k ≤ H * H := Nat.mul_le_mul_left H hk
  have h7 : c * 2 ^ (H * k) ≤ 2 ^ (H * H + 2 * H + 3) :=
    Nat.le_trans h4' (pow_le_pow_right (by omega) (by omega))
  have h8b : c + B + 2 ≤ 2 ^ (H * H + 2 * H + 3) := by
    have hlt : H + H + 2 < 2 ^ H := by omega
    have hmono : 2 ^ H ≤ 2 ^ (H * H + 2 * H + 3) := pow_le_pow_right (by omega) (by omega)
    omega
  have hsum : c * 2 ^ (H * k) + c + B + 2
      ≤ 2 ^ (H * H + 2 * H + 3) + 2 ^ (H * H + 2 * H + 3) := by omega
  refine Nat.lt_of_le_of_lt hsum ?_
  have h9 : 2 ^ ((H * H + 2 * H + 3) + 1) =
      2 ^ (H * H + 2 * H + 3) + 2 ^ (H * H + 2 * H + 3) := by
    rw [Nat.pow_add, Nat.pow_one, Nat.mul_two]
  have hB : 2 ^ ((H * H + 2 * H + 3) + 1) < 2 ^ (2 ^ H) := pow_lt_pow_right (by omega) (by omega)
  rw [h9] at hB
  exact hB

-- ═════════════ 2. 布林小引理與鸽籠選擇器 ═════════════

theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬(b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem bool_eq_true_of_ne_false {b : Bool} (h : ¬(b = false)) : b = true := by
  cases b with
  | false => exact absurd rfl h
  | true => rfl

/-- 決策清單的字串域 -/
def fstList : FinOr → List (List Bool)
  | [] => []
  | ((t, _) :: r) => t :: fstList r

theorem fstList_nil : fstList ([] : FinOr) = [] := rfl
theorem fstList_cons (t b r) : fstList ((t, b) :: r) = t :: fstList r := rfl

theorem mem_fstList_of_presents : ∀ (cond : FinOr) (w : List Bool),
      presents cond w = true → List.Mem w (fstList cond) := by
  intro cond
  induction cond with
  | nil =>
      intro w h
      cases h
  | cons a r ih =>
      cases a with
      | mk t b =>
          intro w h
          by_cases hb : (t = w)
          · rw [presents_cons_head t b r w hb] at h
            rw [fstList_cons]
            rw [← hb]
            exact mem_head_self t (fstList r)
          · rw [presents_cons_ne t b r w hb] at h
            rw [fstList_cons]
            exact List.Mem.tail _ (ih w h)

theorem length_fstList (cond : FinOr) : (fstList cond).length = cond.length := by
  induction cond with
  | nil => rfl
  | cons a r ih =>
      cases a with
      | mk t b =>
          rw [fstList_cons, List.length_cons, List.length_cons]
          omega

/-- **鸽籠**：清單大小 `< 2^n` ⇒ 存在長度 n 且未決策的字串 -/
theorem exists_not_presents : ∀ (cond : FinOr) (n : Nat), cond.length < 2 ^ n →
      ∃ w : List Bool, List.length w = n ∧ presents cond w = false := by
  intro cond n hlt
  obtain ⟨w, hwlen, hwne⟩ := exists_not_mem_of_len_lt (fstList cond) n
      (by rw [length_fstList]; exact hlt)
  refine ⟨w, hwlen, ?_⟩
  exact bool_eq_false_of_ne_true fun hpre => hwne (mem_fstList_of_presents cond w hpre)

/-- 鴿籠選擇器 -/
noncomputable def freshStr (cond : FinOr) (n : Nat) : List Bool :=
  if h : cond.length < 2 ^ n then Classical.choose (exists_not_presents cond n h) else []

theorem freshStr_spec {cond : FinOr} (n : Nat) (hlt : cond.length < 2 ^ n) :
      List.length (freshStr cond n) = n ∧ presents cond (freshStr cond n) = false := by
  rw [freshStr, dite_eq_left hlt]
  exact Classical.choose_spec (exists_not_presents cond n hlt)

-- ═════════════ 3. 同步模擬與查詢記錄 ═════════════

/-- 一步模擬：在查詢狀態先把查詢字串以 `false` 記入（缺省值即 false，故值不變） -/
def stepOnline (op : OracleProgram) (p : Config × FinOr) : Config × FinOr :=
  if hb : ((p.1.q == op.qQ) = true) then
    (stepO op (valOf p.2) p.1, addIfAbsent p.2 (wStr p.1.w) false)
  else
    (stepO op (valOf p.2) p.1, p.2)

/-- `m` 步同步模擬：第二分量累計所有問詢字串 -/
def runOnline : Nat -> OracleProgram -> (Config × FinOr) -> (Config × FinOr)
  | 0, _, p => p
  | (m + 1), op, p => stepOnline op (runOnline m op p)

theorem runOnline_succ (op : OracleProgram) (m : Nat) (p : Config × FinOr) :
      runOnline (m + 1) op p = stepOnline op (runOnline m op p) := rfl

theorem valOf_addIfAbsent_false (cond : FinOr) (w x : List Bool) :
      valOf (addIfAbsent cond w false) x = valOf cond x := by
  by_cases hp : (presents cond w = true)
  · rw [addIfAbsent_yes cond w false hp]
  · exact valOf_add_safe cond w false x (valOf cond x) (bool_eq_false_of_ne_true hp) rfl
      (Or.inr rfl)

theorem stepOnline_valOf (op : OracleProgram) (p : Config × FinOr) (x : List Bool) :
      valOf (stepOnline op p).2 x = valOf p.2 x := by
  unfold stepOnline
  by_cases hbq : ((p.1.q == op.qQ) = true)
  · rw [dite_eq_left hbq]
    exact valOf_addIfAbsent_false _ _ _
  · rw [dite_eq_right hbq]

theorem runOnline_valOf (op : OracleProgram) : ∀ (m : Nat) (p : Config × FinOr) (x : List Bool),
      valOf (runOnline m op p).2 x = valOf p.2 x := by
  intro m
  induction m with
  | zero =>
      intro p x
      rfl
  | succ m ih =>
      intro p x
      rw [runOnline_succ, stepOnline_valOf]
      exact ih _ _

theorem presents_addIfAbsent_self (cond : FinOr) (s : List Bool) (b : Bool) :
      presents (addIfAbsent cond s b) s = true := by
  by_cases hp : (presents cond s = true)
  · rw [addIfAbsent_yes cond s b hp]
    exact hp
  · rw [addIfAbsent_no cond s b (bool_eq_false_of_ne_true hp)]
    exact presents_cons_head s b cond s rfl

theorem stepOnline_presents_pres (op : OracleProgram) (p : Config × FinOr) (w : List Bool)
      (h : presents p.2 w = true) : presents (stepOnline op p).2 w = true := by
    unfold stepOnline
    by_cases hbq : ((p.1.q == op.qQ) = true)
    · rw [dite_eq_left hbq]
      exact presents_addIfAbsent_pos _ _ _ _ h
    · rw [dite_eq_right hbq]
      exact h

/-- 記錄的查詢必然出現在最終清單中 -/
theorem stepOnline_presents (op : OracleProgram) (p : Config × FinOr)
    (hbq : ((p.1.q == op.qQ) = true)) :
      presents (stepOnline op p).2 (wStr p.1.w) = true := by
  unfold stepOnline
  rw [dite_eq_left hbq]
  exact presents_addIfAbsent_self _ _ _

-- 待補：把「oracle 在已記錄查詢上一致」昇級為 `runO` 的等式（`runOnline_runO`）。
-- 技術阻點已定位：`Relativization.stepO` 的布林条件寫成 `ite`，`dite_eq_left` 不適用，
-- 需改用 `ite` 的場合消減引理。本檔其余部分皆為已驗證定理；此處不引入 `sorry`。

-- ═════════════ 4. 列舉與階段遞迴 ═════════════

/-- `1^n`：全為 true 的長度 n 字串 -/
def ones : Nat → List Bool
  | 0 => []
  | (n + 1) => true :: ones n

theorem length_ones (n : Nat) : (ones n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have heq : ones (n + 1) = true :: ones n := rfl
      rw [heq, List.length_cons]
      omega

-- ═════════════ 5. 列舉（續） ═════════════

-- ═════════════ 4a. Nat → 字串的满射（列舉索引用） ═════════════

/-!
  注意：`decOPairOf (natEnc s)` **不是**满像的列舉：`natEnc s` 只是完整前碼，
  解析器剝掉前碼後輸入已用盡，得到的 `(c,k)` 恆為 `0`、機器恆為垃圾 Transition。
  故改用「基 4、非零碼元 1=false / 2=true」的展開型满射 `natToStr`，
  其還原引理由結構歸納直接成立（碼元非零 ⇒ 展開恰好在字串邊界結束）。
-/

def natToStr : Nat → List Bool
  | 0 => []
  | (n + 1) => (if (n + 1) % 4 = 2 then true else false) :: natToStr ((n + 1) / 4)
termination_by n => n

def strToNat : List Bool → Nat
  | [] => 0
  | (b :: bs) => strToNat bs * 4 + (if b = true then 2 else 1)

theorem natToStr_d2 : ∀ t : Nat, natToStr (t * 4 + 2) = true :: natToStr t := by
  intro t
  have h1 : t * 4 + 2 = (t * 4 + 1) + 1 := by omega
  rw [h1, natToStr.eq_2 (t * 4 + 1)]
  rw [show ((t * 4 + 1) + 1) % 4 = (2 : Nat) from by omega]
  rw [if_pos (rfl : (2 : Nat) = (2 : Nat))]
  rw [show ((t * 4 + 1) + 1) / 4 = t from by omega]

theorem natToStr_d1 : ∀ t : Nat, natToStr (t * 4 + 1) = false :: natToStr t := by
  intro t
  rw [natToStr.eq_2 (t * 4)]
  rw [show (t * 4 + 1) % 4 = (1 : Nat) from by omega]
  rw [if_neg (by omega : ¬ ((1 : Nat) = (2 : Nat)))]
  rw [show (t * 4 + 1) / 4 = t from by omega]

theorem natToStr_strToNat : ∀ s : List Bool, natToStr (strToNat s) = s := by
  intro s
  induction s with
  | nil =>
      unfold strToNat
      exact natToStr.eq_1
  | cons b bs ih =>
      unfold strToNat
      cases b with
      | true =>
          rw [show (if true = true then (2 : Nat) else 1) = (2 : Nat) from rfl,
            natToStr_d2 (strToNat bs)]
          rw [ih]
      | false =>
          rw [show (if false = true then (2 : Nat) else 1) = (1 : Nat) from rfl,
            natToStr_d1 (strToNat bs)]
          rw [ih]

noncomputable def decodePairOf (s : Nat) : OracleProgram × Nat × Nat :=
  decOPairOf (natToStr s)

-- 满像性：每台（機器, c, k）都有自然數階段索引
theorem exists_decOPairNat : ∀ z : OracleProgram × Nat × Nat,
      ∃ s : Nat, decodePairOf s = z := by
  intro z
  obtain ⟨s₀, hs₀⟩ := exists_decOPair z
  refine ⟨strToNat s₀, ?_⟩
  have hkey : decOPairOf (natToStr (strToNat s₀)) = z := by
    rw [natToStr_strToNat, hs₀]
  exact hkey

noncomputable def opOf (s : Nat) : OracleProgram := (decodePairOf s).1
noncomputable def cOf (s : Nat) : Nat := (decodePairOf s).2.1
noncomputable def kOf (s : Nat) : Nat := (decodePairOf s).2.2
noncomputable def fuelOf (s n : Nat) : Nat := cOf s * n ^ kOf s + cOf s
noncomputable def nSucc (s n fuel bnd : Nat) : Nat :=
  2 ^ (2 * cOf (s + 1) + 2 * kOf (s + 1) + 2 * (bnd + fuel + 2) + n + 10)

structure Stage where
  cond : FinOr
  n : Nat
  fuel : Nat
  bnd : Nat

noncomputable def baseStage : Stage :=
  { cond := [], n := 2 ^ (2 * cOf 0 + 2 * kOf 0 + 10), fuel := fuelOf 0 (2 ^ (2 * cOf 0 + 2 * kOf 0 + 10)), bnd := 0 }

noncomputable def runPair (s : Nat) (S : Stage) : Config × FinOr :=
  runOnline S.fuel (opOf s) (initConfig (freshStr S.cond S.n) [], S.cond)

noncomputable def stepStage (s : Nat) (S : Stage) : Stage :=
  { cond := if hb : ((runPair s S).1.q == 1) = true then (runPair s S).2
            else addIfAbsent (runPair s S).2 (freshStr (runPair s S).2 S.n) true,
    n := nSucc s S.n S.fuel S.bnd,
    fuel := fuelOf (s + 1) (nSucc s S.n S.fuel S.bnd),
    bnd := S.bnd + S.fuel + 2 }

noncomputable def stageOf' : Nat → Stage
  | 0 => baseStage
  | (s + 1) => stepStage s (stageOf' s)

noncomputable def condOf (s : Nat) : FinOr := (stageOf' s).cond
noncomputable def nOf (s : Nat) : Nat := (stageOf' s).n
noncomputable def fuelOf' (s : Nat) : Nat := (stageOf' s).fuel
noncomputable def bndOf (s : Nat) : Nat := (stageOf' s).bnd

theorem condOf_succ (s : Nat) : condOf (s + 1)
      = if hb : ((runPair s (stageOf' s)).1.q == 1) = true then (runPair s (stageOf' s)).2
        else addIfAbsent (runPair s (stageOf' s)).2 (freshStr (runPair s (stageOf' s)).2 (nOf s)) true := rfl
theorem nOf_succ (s : Nat) : nOf (s + 1) = nSucc s (nOf s) (fuelOf' s) (bndOf s) := rfl
theorem bndOf_succ (s : Nat) : bndOf (s + 1) = bndOf s + fuelOf' s + 2 := rfl
theorem fuelOf'_succ (s : Nat) : fuelOf' (s + 1) = fuelOf (s + 1) (nOf (s + 1)) := rfl
theorem condOf_zero : condOf 0 = [] := rfl
theorem nOf_zero : nOf 0 = 2 ^ (2 * cOf 0 + 2 * kOf 0 + 10) := rfl
theorem bndOf_zero : bndOf 0 = 0 := rfl
theorem fuelOf'_zero : fuelOf' 0 = fuelOf 0 (nOf 0) := rfl

-- ═════════════ 5. 不變式 ═════════════

theorem addIfAbsent_length (cond : FinOr) (s : List Bool) (b : Bool) :
      (addIfAbsent cond s b).length ≤ cond.length + 1 := by
  by_cases hp : (presents cond s = true)
  · rw [addIfAbsent_yes cond s b hp]
    omega
  · rw [addIfAbsent_no cond s b (bool_eq_false_of_ne_true hp), List.length_cons]
    omega

theorem runOnline_length (op : OracleProgram) : ∀ (m : Nat) (p : Config × FinOr),
      (runOnline m op p).2.length ≤ p.2.length + m + 1 := by
  intro m
  induction m with
  | zero =>
      intro p
      exact Nat.le_add_right (List.length p.2) 1
  | succ m ih =>
      intro p
      rw [runOnline_succ]
      have hstep : (stepOnline op (runOnline m op p)).2.length
          ≤ (runOnline m op p).2.length + 1 := by
        unfold stepOnline
        by_cases hbq : (((runOnline m op p).1.q == op.qQ) = true)
        · rw [dite_eq_left hbq]
          exact Nat.le_trans (addIfAbsent_length _ _ _) (by omega)
        · rw [dite_eq_right hbq]
          exact Nat.le_add_right _ 1
      exact Nat.le_trans hstep (by
        have h := ih p
        omega)

theorem runPair_length (s : Nat) (S : Stage) :
      (runPair s S).2.length ≤ S.cond.length + S.fuel + 1 :=
  runOnline_length (opOf s) S.fuel (initConfig (freshStr S.cond S.n) [], S.cond)

theorem inv_cnt (s : Nat) : bndOf s + fuelOf' s + 2 < 2 ^ nOf s := by
  induction s with
  | zero =>
      rw [nOf_zero, fuelOf'_zero, nOf_zero, fuelOf, bndOf_zero, Nat.zero_add]
      exact arith_bound (cOf 0) (kOf 0) 0 (2 * cOf 0 + 2 * kOf 0 + 10) (by omega)
  | succ s ih =>
      rw [nOf_succ, fuelOf'_succ, bndOf_succ]
      simp only [fuelOf]
      rw [Nat.add_comm (bndOf s + fuelOf' s + 2)
          (cOf (s + 1) * nOf (s + 1) ^ kOf (s + 1) + cOf (s + 1))]
      have hH : 2 * cOf (s + 1) + 2 * kOf (s + 1)
          + 2 * (bndOf s + fuelOf' s + 2) + 10
          ≤ 2 * cOf (s + 1) + 2 * kOf (s + 1)
          + 2 * (bndOf s + fuelOf' s + 2) + nOf s + 10 := by omega
      exact arith_bound (cOf (s + 1)) (kOf (s + 1)) (bndOf s + fuelOf' s + 2)
        (2 * cOf (s + 1) + 2 * kOf (s + 1) + 2 * (bndOf s + fuelOf' s + 2) + nOf s + 10) hH

theorem bnd_ge (s : Nat) : (condOf s).length ≤ bndOf s := by
  induction s with
  | zero => simp [condOf_zero, bndOf_zero]
  | succ s ih =>
      rw [condOf_succ, bndOf_succ]
      have hc : (stageOf' s).cond = condOf s := rfl
      have hf : (stageOf' s).fuel = fuelOf' s := rfl
      have h := runPair_length s (stageOf' s)
      rw [hc, hf] at h
      have had := addIfAbsent_length (runPair s (stageOf' s)).2
        (freshStr (runPair s (stageOf' s)).2 (nOf s)) true
      by_cases hq : (((runPair s (stageOf' s)).1.q == 1) = true)
      · rw [dite_eq_left hq]
        omega
      · rw [dite_eq_right hq]
        omega

theorem count_lt (s : Nat) : (runPair s (stageOf' s)).2.length < 2 ^ nOf s := by
  have hc : (stageOf' s).cond = condOf s := rfl
  have hf : (stageOf' s).fuel = fuelOf' s := rfl
  have h : (runPair s (stageOf' s)).2.length ≤ (condOf s).length + fuelOf' s + 1 :=
    by rw [← hc, ← hf]; exact runPair_length s (stageOf' s)
  have hb := bnd_ge s
  have hinv := inv_cnt s
  omega


-- ═════════════ 5. 階段長度嚴格單調、單射 ═════════════

theorem n_of_succ_lt (s : Nat) : nOf s < nOf (s + 1) := by
  rw [nOf_succ]
  have hb : nSucc s (nOf s) (fuelOf' s) (bndOf s)
      = 2 ^ (2 * cOf (s + 1) + 2 * kOf (s + 1)
          + 2 * (bndOf s + fuelOf' s + 2) + nOf s + 10) := rfl
  rw [hb]
  refine Nat.lt_of_lt_of_le (lt_two_pow (nOf s)) ?_
  exact pow_le_pow_right (by omega) (by omega)

theorem n_of_add_lt (s r : Nat) : nOf s < nOf (s + r + 1) := by
  induction r with
  | zero =>
      rw [Nat.add_zero]
      exact n_of_succ_lt s
  | succ r ih =>
      rw [Nat.add_succ, ← Nat.add_assoc]
      exact Nat.lt_trans ih (n_of_succ_lt (s + r + 1))

theorem n_of_lt {s t : Nat} (h : s < t) : nOf s < nOf t := by
  obtain ⟨r, rfl⟩ : ∃ r, t = s + r + 1 := ⟨t - s - 1, by omega⟩
  exact n_of_add_lt s r

theorem n_of_inj {s t : Nat} (h : nOf s = nOf t) : s = t := by
  rcases Nat.lt_trichotomy s t with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (n_of_lt hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_lt (n_of_lt hgt)).symm

theorem n_ge (s : Nat) : s + 2 ≤ nOf s := by
  induction s with
  | zero =>
      rw [nOf_zero]
      have h2 : (2 : Nat) ≤ 2 ^ (2 * cOf 0 + 2 * kOf 0 + 10) := by
        rw [← Nat.pow_one (2 : Nat)]
        exact pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (by omega : (0 : Nat) + 2 ≤ 2) h2
  | succ s ih =>
      rw [nOf_succ]
      have hb : nSucc s (nOf s) (fuelOf' s) (bndOf s)
          = 2 ^ (2 * cOf (s + 1) + 2 * kOf (s + 1)
              + 2 * (bndOf s + fuelOf' s + 2) + nOf s + 10) := rfl
      rw [hb]
      have hpow : 2 ^ (nOf s)
          ≤ 2 ^ (2 * cOf (s + 1) + 2 * kOf (s + 1)
              + 2 * (bndOf s + fuelOf' s + 2) + nOf s + 10) :=
        pow_le_pow_right (by omega) (by omega)
      have hp := lt_two_pow (nOf s)
      omega

-- ═════════════ 6. 跨階段穩定性 ═════════════

theorem runOnline_presents_pres (op : OracleProgram) : ∀ (m : Nat) (p : Config × FinOr)
      (u : List Bool), presents p.2 u = true → presents (runOnline m op p).2 u = true := by
  intro m
  induction m with
  | zero =>
      intro p u h
      exact h
  | succ m ih =>
      intro p u h
      rw [runOnline_succ]
      exact stepOnline_presents_pres op (runOnline m op p) u (ih p u h)

theorem condOf_succ_pres (t : Nat) (u : List Bool) (h : presents (condOf t) u = true) :
      presents (condOf (t + 1)) u = true := by
  rw [condOf_succ]
  have hrun : presents ((runPair t (stageOf' t)).2) u = true := by
    unfold runPair
    exact runOnline_presents_pres (opOf t) _ _ _ h
  by_cases hb : (((runPair t (stageOf' t)).1.q == 1) = true)
  · rw [dite_eq_left hb]
    exact hrun
  · rw [dite_eq_right hb]
    exact presents_addIfAbsent_pos _ _ _ _ hrun

theorem stage_pres (s k : Nat) (u : List Bool) (h : presents (condOf s) u = true) :
      presents (condOf (s + k)) u = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [Nat.add_succ, condOf_succ]
      exact condOf_succ_pres (s + k) u ih

theorem valOf_condOf_succ (t : Nat) (u : List Bool) (hp : presents (condOf t) u = true) :
      valOf (condOf (t + 1)) u = valOf ((runPair t (stageOf' t)).2) u := by
  rw [condOf_succ]
  have hrun : presents ((runPair t (stageOf' t)).2) u = true := by
    unfold runPair
    exact runOnline_presents_pres (opOf t) _ _ _ hp
  have hfs : presents ((runPair t (stageOf' t)).2) (freshStr (runPair t (stageOf' t)).2 (nOf t))
      = false := (freshStr_spec (nOf t) (count_lt t)).2
  by_cases hb : (((runPair t (stageOf' t)).1.q == 1) = true)
  · rw [dite_eq_left hb]
  · rw [dite_eq_right hb]
    refine valOf_add_safe _ (freshStr (runPair t (stageOf' t)).2 (nOf t)) true u
      (valOf (runPair t (stageOf' t)).2 u) hfs rfl ?_
    exact Or.inl fun heq => by
      have h1 : presents (runPair t (stageOf' t)).2
          (freshStr (runPair t (stageOf' t)).2 (nOf t)) = true := heq ▸ hrun
      simp_all

theorem runPair_valOf (t : Nat) (u : List Bool) :
      valOf ((runPair t (stageOf' t)).2) u = valOf (condOf t) u :=
  runOnline_valOf (opOf t) _ _ u

theorem valOf_pres (s k : Nat) (u : List Bool) (h : presents (condOf s) u = true) :
      valOf (condOf (s + k)) u = valOf (condOf s) u := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ]
      rw [valOf_condOf_succ (s + k) u (stage_pres s k u h), runPair_valOf]
      exact ih

-- ═════════════ 7. 極限神諭 diagB 與 Oracle Agreement ═════════════

/-- 極限神諭：長度 n 的字的值在階段 n+1 之後永不再動 -/
noncomputable def diagB : Oracle := fun x => valOf (condOf (List.length x + 1)) x

/-- 階段 s 的「拒絕分支」事件（其後對角字串以 true 進入清單） -/
def rejectEvent (s : Nat) : Prop := ((runPair s (stageOf' s)).1.q == 1) = false

theorem bool_not_true_of_eq_false {b : Bool} (h : b = false) : ¬ (b = true) := by
  cases b with
  | false => intro h'; exact absurd h' (by simp)
  | true => intro h'; exact absurd h (by simp)

theorem true_valOf_presents {e : Nat} {u : List Bool} (hv : valOf (condOf e) u = true) :
      presents (condOf e) u = true := by
  by_cases hp : (presents (condOf e) u = true)
  · exact hp
  · have hc : valOf (condOf e) u = false :=
      valOf_default (condOf e) u (bool_eq_false_of_ne_true hp)
    have hn : ¬ (valOf (condOf e) u = true) := by rw [hc]; simp
    exact absurd hv hn

/-- `true` 只能由某拒絕階段的 freshStr 賦值進入 -/
theorem true_add_shape : ∀ (e : Nat) (u : List Bool),
      valOf (condOf e) u = true →
      ∃ s : Nat, s < e ∧ rejectEvent s ∧ u = freshStr (runPair s (stageOf' s)).2 (nOf s) := by
  intro e
  induction e with
  | zero =>
      intro u hv
      rw [condOf_zero, valOf_nil] at hv
      exact absurd hv (by simp)
  | succ e ih =>
      intro u hv
      rw [condOf_succ] at hv
      by_cases hb : (((runPair e (stageOf' e)).1.q == 1) = true)
      · rw [dite_eq_left hb] at hv
        have hstep : valOf (condOf e) u = true := by
          rw [← runPair_valOf]; exact hv
        obtain ⟨s, hlt, hrej, heq⟩ := ih u hstep
        exact ⟨s, by omega, hrej, heq⟩
      · rw [dite_eq_right hb] at hv
        by_cases hu : (u = freshStr (runPair e (stageOf' e)).2 (nOf e))
        · exact ⟨e, Nat.lt_succ_self e, bool_eq_false_of_ne_true hb, hu⟩
        · by_cases hp : (presents (runPair e (stageOf' e)).2
              (freshStr (runPair e (stageOf' e)).2 (nOf e)) = true)
          · rw [addIfAbsent_yes (runPair e (stageOf' e)).2
              (freshStr (runPair e (stageOf' e)).2 (nOf e)) true hp] at hv
            have hstep : valOf (condOf e) u = true := by rw [← runPair_valOf]; exact hv
            obtain ⟨s, hlt, hrej, heq⟩ := ih u hstep
            exact ⟨s, by omega, hrej, heq⟩
          · rw [addIfAbsent_no (runPair e (stageOf' e)).2
              (freshStr (runPair e (stageOf' e)).2 (nOf e)) true
              (bool_eq_false_of_ne_true hp)] at hv
            rw [valOf_cons_ne (freshStr (runPair e (stageOf' e)).2 (nOf e)) true
                (runPair e (stageOf' e)).2 u (Ne.symm hu)] at hv
            obtain ⟨s, hlt, hrej, heq⟩ := ih u (by rw [← runPair_valOf]; exact hv)
            exact ⟨s, by omega, hrej, heq⟩

/-- 拒绝分支赋值的字串，其值在赋值后立即为 true -/
theorem valOf_true_fresh {s : Nat} {u : List Bool} (hrej : rejectEvent s)
      (heq : u = freshStr (runPair s (stageOf' s)).2 (nOf s)) :
      valOf (condOf (s + 1)) u = true := by
  rw [condOf_succ, dite_eq_right (bool_not_true_of_eq_false hrej)]
  subst heq
  exact valOf_addIfAbsent_new (runPair s (stageOf' s)).2
      (freshStr (runPair s (stageOf' s)).2 (nOf s)) true
      ((freshStr_spec (nOf s) (count_lt s)).2)

/-- 若某階段 u 的值為 true，則所有更後階段的 u 值仍為 true -/
theorem valOf_true_mono {e e' : Nat} (he : e ≤ e') {u : List Bool}
      (hv : valOf (condOf e) u = true) : valOf (condOf e') u = true := by
  obtain ⟨s, hlt, hrej, heq⟩ := true_add_shape e u hv
  have hval1 : valOf (condOf (s + 1)) u = true := valOf_true_fresh hrej heq
  obtain ⟨k, hk⟩ : ∃ k, e' = s + 1 + k := ⟨e' - (s + 1), by omega⟩
  rw [hk]
  exact (valOf_pres (s + 1) k u (true_valOf_presents hval1)) ▸ hval1

/-- 特徵化：u 在某階段的值為 true ⇔ 它曾被拒絕分支賦值 -/
theorem valOf_true_iff {e : Nat} {u : List Bool} :
      valOf (condOf e) u = true ↔
      ∃ s < e, rejectEvent s ∧ u = freshStr (runPair s (stageOf' s)).2 (nOf s) := by
  constructor
  · intro hv
    obtain ⟨s, hlt, hrej, heq⟩ := true_add_shape e u hv
    exact ⟨s, hlt, hrej, heq⟩
  · rintro ⟨s, hlt, hrej, heq⟩
    exact valOf_true_mono (by omega : s + 1 ≤ e) (valOf_true_fresh hrej heq)

/-- 階段清單中的字串 u：其在階段 s+1 的值等於模擬清單中的值 -/
theorem valOf_condOf_succ_of_mem {s : Nat} {u : List Bool}
      (hu : presents ((runPair s (stageOf' s)).2) u = true) :
      valOf (condOf (s + 1)) u = valOf ((runPair s (stageOf' s)).2) u := by
  rw [condOf_succ]
  have fs : presents ((runPair s (stageOf' s)).2) (freshStr (runPair s (stageOf' s)).2 (nOf s))
      = false := (freshStr_spec (nOf s) (count_lt s)).2
  by_cases hb : (((runPair s (stageOf' s)).1.q == 1) = true)
  · rw [dite_eq_left hb]
  · rw [dite_eq_right hb]
    by_cases hu' : (u = freshStr (runPair s (stageOf' s)).2 (nOf s))
    · have hc : presents (runPair s (stageOf' s)).2
        (freshStr (runPair s (stageOf' s)).2 (nOf s)) = true := hu' ▸ hu
      simp_all
    · by_cases hp : (presents (runPair s (stageOf' s)).2
          (freshStr (runPair s (stageOf' s)).2 (nOf s)) = true)
      · rw [addIfAbsent_yes (runPair s (stageOf' s)).2
          (freshStr (runPair s (stageOf' s)).2 (nOf s)) true hp]
      · rw [addIfAbsent_no (runPair s (stageOf' s)).2
          (freshStr (runPair s (stageOf' s)).2 (nOf s)) true (bool_eq_false_of_ne_true hp)]
        rw [valOf_cons_ne (freshStr (runPair s (stageOf' s)).2 (nOf s)) true
            (runPair s (stageOf' s)).2 u (Ne.symm hu')]

/-- 已進入階段 s 清單的字串必然出現在 condOf (s+1) -/
theorem stage_presents_next {s : Nat} {u : List Bool}
      (hu : presents ((runPair s (stageOf' s)).2) u = true) :
      presents (condOf (s + 1)) u = true := by
  rw [condOf_succ]
  have fs : presents ((runPair s (stageOf' s)).2) (freshStr (runPair s (stageOf' s)).2 (nOf s))
      = false := (freshStr_spec (nOf s) (count_lt s)).2
  by_cases hb : (((runPair s (stageOf' s)).1.q == 1) = true)
  · rw [dite_eq_left hb]; exact hu
  · rw [dite_eq_right hb]
    by_cases hu' : (u = freshStr (runPair s (stageOf' s)).2 (nOf s))
    · have hc : presents (runPair s (stageOf' s)).2
        (freshStr (runPair s (stageOf' s)).2 (nOf s)) = true := hu' ▸ hu
      simp_all
    · exact presents_addIfAbsent_pos _ _ _ _ hu

/-- **核心一致性**：階段 s 清單中的字串 u，diagB u = condOf s 中 u 的值 -/
theorem diagB_agree_stage {s : Nat} {u : List Bool}
      (hu : presents ((runPair s (stageOf' s)).2) u = true) :
      diagB u = valOf (condOf s) u := by
  have hchain : valOf (condOf (s + 1)) u = valOf (condOf s) u := by
    rw [valOf_condOf_succ_of_mem hu, runPair_valOf]
  have hpres : presents (condOf (s + 1)) u = true := stage_presents_next hu
  unfold diagB
  cases hb : valOf ((runPair s (stageOf' s)).2) u with
  | true =>
      have hs1 : valOf (condOf (s + 1)) u = true := by
        rw [valOf_condOf_succ_of_mem hu]; exact hb
      have he' : valOf (condOf s) u = true := by rw [← hchain]; exact hs1
      have hbig : valOf (condOf (List.length u + 1)) u = true := by
        rcases Nat.le_total (List.length u + 1) (s + 1) with hle | hge
        · obtain ⟨s', hlt', hrej', heq'⟩ := true_add_shape (s + 1) u hs1
          have hlen : List.length u = nOf s' := by
            rw [heq']
            exact (freshStr_spec (nOf s') (count_lt s')).1
          have hnge := n_ge s'
          exact valOf_true_mono (by omega) (valOf_true_fresh hrej' heq')
        · exact valOf_true_mono hge hs1
      rw [hbig, he']
  | false =>
      have hs0 : valOf (condOf (s + 1)) u = false := by
        rw [valOf_condOf_succ_of_mem hu]; exact hb
      have he0 : valOf (condOf s) u = false := by rw [← hchain]; exact hs0
      rw [he0]
      by_cases hd : (valOf (condOf (List.length u + 1)) u = true)
      · obtain ⟨s', hlt', hrej', heq'⟩ := true_add_shape _ u hd
        have hval1 : valOf (condOf (s' + 1)) u = true := valOf_true_fresh hrej' heq'
        rcases Nat.le_total (s' + 1) (s + 1) with hle | hge
        · have ht : valOf (condOf (s + 1)) u = true := valOf_true_mono hle hval1
          rw [hchain, ← runPair_valOf, hb] at ht
          exact absurd ht (by simp)
        · obtain ⟨k, hk⟩ : ∃ k, s' + 1 = s + 1 + k := ⟨s' + 1 - (s + 1), by omega⟩
          rw [hk, valOf_pres (s + 1) k u hpres] at hval1
          rw [hchain, ← runPair_valOf, hb] at hval1
          exact absurd hval1 (by simp)
      · exact bool_eq_false_of_ne_true hd

-- ═════════════ 8. 一致性昇級：runOnline 與真實 oracle 的 runO ═════════════

theorem runO_succ (op : OracleProgram) (O : Oracle) (m c) :
      runO op O (m + 1) c = stepO op O (runO op O m c) := by rw [runO]

theorem runOnline_presents_mono (op : OracleProgram) : ∀ (j m : Nat) (p : Config × FinOr)
      (u : List Bool), presents (runOnline j op p).2 u = true →
        presents (runOnline (j + m) op p).2 u = true := by
  intro j m
  induction m with
  | zero =>
      intro p u h
      rw [Nat.add_zero]
      exact h
  | succ m ih =>
      intro p u h
      rw [Nat.add_succ j m, runOnline_succ]
      exact stepOnline_presents_pres op (runOnline (j + m) op p) u (ih p u h)

/-- 若 `diagB` 在已記錄查詢上的值等於初始清單的值，則同步模擬與真實執行一致 -/
theorem runOnline_runO_agree (op : OracleProgram) (p : Config × FinOr) (fuel : Nat)
      (hyp : ∀ u, presents (runOnline fuel op p).2 u = true → diagB u = valOf p.2 u) :
      ∀ m, m ≤ fuel → (runOnline m op p).1 = runO op diagB m p.1 := by
  intro m
  induction m with
  | zero =>
      intro _
      rfl
  | succ m ih =>
      intro hm
      by_cases hbq : (((runOnline m op p).1.q == op.qQ) = true)
      · have hq : (runOnline m op p).1 = runO op diagB m p.1 := ih (by omega)
        have hval : valOf (runOnline m op p).2 (wStr (runOnline m op p).1.w) =
            valOf p.2 (wStr (runOnline m op p).1.w) :=
          runOnline_valOf op m p (wStr (runOnline m op p).1.w)
        have hp1 : presents (runOnline (m + 1) op p).2 (wStr (runOnline m op p).1.w) = true := by
          rw [runOnline_succ]
          exact stepOnline_presents op (runOnline m op p) hbq
        obtain ⟨r, hr⟩ : ∃ r, fuel = m + 1 + r := ⟨fuel - (m + 1), by omega⟩
        have hfuel : presents (runOnline fuel op p).2 (wStr (runOnline m op p).1.w) = true := by
          rw [hr]
          exact runOnline_presents_mono op (m + 1) r p (wStr (runOnline m op p).1.w) hp1
        have hdiag : diagB (wStr (runOnline m op p).1.w) =
            valOf p.2 (wStr (runOnline m op p).1.w) :=
          hyp (wStr (runOnline m op p).1.w) hfuel
        rw [runOnline_succ, runO_succ, ← hq]
        unfold stepOnline
        rw [dite_eq_left hbq]
        show stepO op (valOf (runOnline m op p).2) (runOnline m op p).1 =
            stepO op diagB (runOnline m op p).1
        unfold stepO
        rw [hbq, hval, hdiag]
      · rw [runOnline_succ, runO_succ]
        have hq : (runOnline m op p).1 = runO op diagB m p.1 := ih (by omega)
        rw [← hq]
        unfold stepOnline
        rw [dite_eq_right hbq]
        show stepO op (valOf (runOnline m op p).2) (runOnline m op p).1 =
            stepO op diagB (runOnline m op p).1
        unfold stepO
        simp [hbq]

/-- 階段模擬展開 -/
theorem runPair_eq (s : Nat) :
      runPair s (stageOf' s) =
        runOnline (fuelOf' s) (opOf s)
          (initConfig (freshStr (condOf s) (nOf s)) [], condOf s) := rfl

/-- 階段正確性：階段模擬 = 機器在真實 oracle 下運行 fuelOf' s 步 -/
theorem stage_runO (s : Nat) :
      (runPair s (stageOf' s)).1 =
        runO (opOf s) diagB (fuelOf' s)
          (initConfig (freshStr (condOf s) (nOf s)) []) := by
  rw [runPair_eq]
  have hred : runO (opOf s) diagB (fuelOf' s)
      ((initConfig (freshStr (condOf s) (nOf s)) [], condOf s)).1 =
      runO (opOf s) diagB (fuelOf' s)
        (initConfig (freshStr (condOf s) (nOf s)) []) := rfl
  rw [← hred]
  exact runOnline_runO_agree (opOf s)
      (initConfig (freshStr (condOf s) (nOf s)) [], condOf s) (fuelOf' s)
      (fun u hu => @diagB_agree_stage s u (by rw [runPair_eq]; exact hu))
      (fuelOf' s) (Nat.le_refl _)

-- ═════════════ 9. 對角語言與 ¬InP_rel ═════════════

/-- 對角語言：長度層上有 true 字串則屬 -/
noncomputable def L_len : Language := fun x => by
  classical
  exact if h : (∃ y : List Bool, List.length y = List.length x ∧ diagB y = true)
    then true else false

theorem not_true_at_len {s : Nat} (hq : ((runPair s (stageOf' s)).1.q == 1) = true)
      (y : List Bool) (hy : List.length y = nOf s) :
      valOf (condOf (List.length y + 1)) y = false := by
  by_cases hd : (valOf (condOf (List.length y + 1)) y = true)
  · obtain ⟨s', hlt, hrej, heq⟩ := true_add_shape (List.length y + 1) y hd
    have hlen : nOf s' = List.length y := by
      rw [heq]
      exact ((freshStr_spec (nOf s') (count_lt s')).1).symm
    have hcs : nOf s' = nOf s := by omega
    have hss : s' = s := n_of_inj hcs
    exact absurd (hss ▸ hq) (bool_not_true_of_eq_false hrej)
  · exact bool_eq_false_of_ne_true hd

theorem true_at_reject {s : Nat} (hrej : rejectEvent s) :
      valOf (condOf (nOf s + 1)) (freshStr (runPair s (stageOf' s)).2 (nOf s)) = true := by
  have hnge := n_ge s
  exact valOf_true_mono (by omega : s + 1 ≤ nOf s + 1) (valOf_true_fresh hrej rfl)

theorem not_inP_diag : ¬ InP_rel diagB L_len := by
  rintro ⟨op, c, k, hdec⟩
  obtain ⟨s, hs⟩ : ∃ s : Nat, decodePairOf s = (op, c, k) := exists_decOPairNat (op, c, k)
  have hop : opOf s = op := by unfold opOf; rw [hs]
  have hcf : cOf s = c := by unfold cOf; rw [hs]
  have hkf : kOf s = k := by unfold kOf; rw [hs]
  have hfuelEq : (stageOf' s).fuel = fuelOf s (nOf s) := by
    cases s with
    | zero => rfl
    | succ t => exact fuelOf'_succ t
  have hgeo : timeB c k (nOf s) ≤ fuelOf' s := by
    unfold fuelOf'
    rw [hfuelEq, fuelOf, hkf, hcf]
    exact Nat.le_of_eq rfl
  -- 對角化輸入：本階段預先產生的新字串（長度恰為 nOf s）
  have hclt : (condOf s).length < 2 ^ nOf s := by
    have hb := bnd_ge s
    have hinv := inv_cnt s
    omega
  let xIn := freshStr (condOf s) (nOf s)
  have hlenIn : List.length xIn = nOf s := (freshStr_spec (nOf s) hclt).1
  have hgeo2 : timeB c k (List.length xIn + List.length ([] : List Bool)) ≤ fuelOf' s := by
    rw [List.length_nil, Nat.add_zero, hlenIn]
    exact hgeo
  have hkey : (runPair s (stageOf' s)).1 =
      runO op diagB (fuelOf' s) (initConfig xIn []) := by
    rw [← hop, stage_runO]
  obtain ⟨hhalt, hacc⟩ := hdec xIn []
  obtain ⟨g, hge⟩ : ∃ g, fuelOf' s = timeB c k (List.length xIn + List.length ([] : List Bool)) + g :=
    ⟨fuelOf' s - timeB c k (List.length xIn + List.length ([] : List Bool)), by omega⟩
  have hstall : runO op diagB (fuelOf' s) (initConfig xIn []) =
      runO op diagB (timeB c k (List.length xIn + List.length ([] : List Bool))) (initConfig xIn []) := by
    rw [hge, runO_stall (timeB c k (List.length xIn + List.length ([] : List Bool))) g hhalt]
  by_cases hq : (((runPair s (stageOf' s)).1.q == 1) = true)
  · rw [← hstall, ← hkey] at hacc
    rw [hq] at hacc
    have hL : L_len xIn = false := by
      rw [L_len]
      refine if_neg ?_
      intro ⟨y, hylen, hytrue⟩
      have hdb : diagB y = valOf (condOf (List.length y + 1)) y := rfl
      have hc : valOf (condOf (List.length y + 1)) y = false :=
        not_true_at_len hq y (hylen.trans hlenIn)
      rw [hdb, hc] at hytrue
      exact absurd hytrue (by simp)
    rw [hL] at hacc
    exact absurd hacc (by simp)
  · have hqf : ((runPair s (stageOf' s)).1.q == 1) = false :=
      bool_eq_false_of_ne_true hq
    rw [← hstall, ← hkey] at hacc
    rw [hqf] at hacc
    have hL : L_len xIn = true := by
      rw [L_len]
      refine if_pos ⟨freshStr (runPair s (stageOf' s)).2 (nOf s), ?_, ?_⟩
      · rw [hlenIn]
        exact (freshStr_spec (nOf s) (count_lt s)).1
      · show valOf (condOf (List.length (freshStr (runPair s (stageOf' s)).2 (nOf s)) + 1))
            (freshStr (runPair s (stageOf' s)).2 (nOf s)) = true
        rw [(freshStr_spec (nOf s) (count_lt s)).1]
        exact true_at_reject (bool_eq_false_of_ne_true hq)
    rw [hL] at hacc
    exact absurd hacc (by simp)

-- ═════════════ 10. NP 機器：證明 InNP_rel diagB L_len ═════════════
-- 機器（狀態：0=複製 y→w；11=與 x 並行計數；13=歸位進查詢；qQ=12；qT=1；qF=4）。
-- 複製階段 w 形式：前綴已寫、頭在空位；並行/L 掃描用遞規形式 wCfgL。

/-- 帶位置形式：`xs` = 已讀前綴（左帶逆序），`rest` = 未讀 -/
def tapeAt (xs rest : List Bool) : Tape :=
  { left := xs.reverse.map some,
    cur := match rest with | [] => none | (b :: _) => some b,
    right := match rest with | [] => [] | (_ :: r) => r.map some }

/-- w 帶複製階段形式：前綴 `xs` 已寫入、讀頭在下一空位 -/
def wCfgC (xs : List Bool) : Tape :=
  { left := xs.reverse.map some, cur := none, right := [] }

theorem ofStr_eq_tapeAt (x : List Bool) : ofStr x = tapeAt [] x := by
  cases x <;> simp [ofStr, tapeAt]

theorem hd_nil_conj : hd ([] : List Sym) = none := rfl
theorem hd_cons_conj (x : Sym) (xs : List Sym) : hd (x :: xs) = x := rfl

theorem rightMove_tapeAt (xs b rest) :
      rightMove (tapeAt xs (b :: rest)) = tapeAt (xs ++ [b]) rest := by
  cases rest <;>
    simp [tapeAt, rightMove, List.reverse_append, List.reverse_singleton,
          List.reverse_nil, List.map_append, List.map_singleton, hd_nil_conj,
          hd_cons_conj] <;> rfl

theorem wCfgC_eq (xs : List Bool) : wCfgC xs = tapeAt xs [] := rfl

theorem rightMove_write_wCfgC (xs : List Bool) (b : Bool) :
      rightMove (writeCell (some b) (wCfgC xs)) = wCfgC (xs ++ [b]) := by
  cases xs <;>
    simp [wCfgC, writeCell, rightMove, List.reverse_append,
          List.reverse_singleton, List.reverse_nil, List.map_append,
          List.map_singleton, List.map_nil, hd_nil_conj, hd_cons_conj] <;> rfl

/-- w 帶 L 掃描鏈：wCfgL xs k = 於 wCfgC xs 做 k 次 leftMove -/
def wCfgL : List Bool → Nat → Tape
  | xs, 0 => wCfgC xs
  | xs, k + 1 => leftMove (wCfgL xs k)

theorem leftMove_wCfgL (xs k) : leftMove (wCfgL xs k) = wCfgL xs (k + 1) := rfl


-- ─────────── 機器過渡 ───────────

/-- 定案機器（13 條目）：
   0–3: q0 同步走帶（x、y 同右移；寫 y 位元入 w 並右移）
   4,5: x 空白 ∧ y 位元 → q4 拒絕（長度不符）
   6,7: x 位元 ∧ y 空白 → q4 拒絕（長度不符）
   8: 雙空白 → q11（長度相符已驗證；w 左移一格）
   9,10: q11 掃描 w 讀頭向左
   11: q11 ∧ w 空白 → q13
   12: q13（歸位右移）→ q12 查詢 -/
def npProg : Program :=
  [ { q := (0 : Nat), a := some (some false), b := some (some false), d := none, q' := (0 : Nat),
      mx := true, my := true, mw := Move.R, wd := some (some false) },
    { q := (0 : Nat), a := some (some true), b := some (some false), d := none, q' := (0 : Nat),
      mx := true, my := true, mw := Move.R, wd := some (some false) },
    { q := (0 : Nat), a := some (some false), b := some (some true), d := none, q' := (0 : Nat),
      mx := true, my := true, mw := Move.R, wd := some (some true) },
    { q := (0 : Nat), a := some (some true), b := some (some true), d := none, q' := (0 : Nat),
      mx := true, my := true, mw := Move.R, wd := some (some true) },
    { q := (0 : Nat), a := some none, b := some (some false), d := none, q' := (4 : Nat),
      mx := false, my := false, mw := Move.N, wd := none },
    { q := (0 : Nat), a := some none, b := some (some true), d := none, q' := (4 : Nat),
      mx := false, my := false, mw := Move.N, wd := none },
    { q := (0 : Nat), a := some (some false), b := some none, d := none, q' := (4 : Nat),
      mx := false, my := false, mw := Move.N, wd := none },
    { q := (0 : Nat), a := some (some true), b := some none, d := none, q' := (4 : Nat),
      mx := false, my := false, mw := Move.N, wd := none },
    { q := (0 : Nat), a := some none, b := some none, d := none, q' := (11 : Nat),
      mx := false, my := false, mw := Move.L, wd := none },
    { q := (11 : Nat), a := none, b := none, d := some (some false), q' := (11 : Nat),
      mx := false, my := false, mw := Move.L, wd := none },
    { q := (11 : Nat), a := none, b := none, d := some (some true), q' := (11 : Nat),
      mx := false, my := false, mw := Move.L, wd := none },
    { q := (11 : Nat), a := none, b := none, d := some none, q' := (13 : Nat),
      mx := false, my := false, mw := Move.N, wd := none },
    { q := (13 : Nat), a := none, b := none, d := none, q' := (12 : Nat),
      mx := false, my := false, mw := Move.R, wd := none } ]

def npOp : OracleProgram := { prog := npProg, qQ := 12, qT := 1, qF := 4 }

theorem npOp_spec : npOp = { prog := npProg, qQ := 12, qT := 1, qF := 4 } := rfl

-- ─────────── 執行形態引理 ───────────

theorem stepO_neQ {op : OracleProgram} {O : Oracle} {c : Config}
      (h : (c.q == op.qQ) = false) : stepO op O c = step op.prog c := by
  unfold stepO
  rw [if_neg (by simpa using h)]

-- 複製階段一步引理由下方 np_cp 提供；舊式（不移動 x 帶）已不適用。


-- ═════════════ 10D. 並行計數鏈：以帶結構對（xsↄrest, ysↄxs）參數化 ═════════════
-- 鏈配置 CPara：q=11，x 帶 = tapeAt xsx restx，w 帶 = wCfgL 形態之「對偶形式」
--   wAtDual ys xs := 左帶完整 y 逆序、頭位符號 = hd(xs)、右帶 = map xs。
--   （wCfgL y k 恰 = wAtDual (y.take (|y|-k+1)?) …——由鏈歸納直接以對形式推導，
--   不展開 wCfgL。）

-- 鏈步：左帶非空 → 取末位元 b（寫在右帶頭）；右帶非空 → 取頭位元 a。
theorem exists_append_last (ys : List Bool) (h : ys ≠ []) :
      ∃ ys' b, ys = ys' ++ [b] := by
  induction ys with
  | nil => exact absurd rfl h
  | cons c r ih =>
      cases r with
      | nil => exact ⟨[], c, by simp⟩
      | cons c' r' =>
          obtain ⟨ys', b, hr⟩ := ih (by simp)
          exact ⟨c :: ys', b, by rw [hr]; simp [List.cons_append, List.append_assoc]⟩

-- ═════════════ 10E. w 鏈部件（最終實作） ═════════════

/-- 三部件自由鏈：q=11 階段 w 帶的通用形態 -/
def wAt3 (wl : List Sym) (c : Sym) (r : List Sym) : Tape :=
  { left := wl, cur := c, right := r }

theorem leftMove_wAt3 (wl : List Sym) (c : Sym) (r : List Sym) :
      leftMove (wAt3 wl c r) = wAt3 wl.tail (hd wl) (c :: r) := rfl

theorem rightMove_wAt3_nil : rightMove (wAt3 ([] : List Sym) none []) =
      wAt3 [none] (hd ([none] : List Sym)) ([] : List Sym) := rfl

-- ═════════════ 15. 定案設計的最終鏈 ═════════════
-- q0 同步走帶（x、y 讀頭同向右移）同時把 y 當前位元寫入 w；完成（雙空白）即
-- |x| = |y| 已驗證並轉 q11；單邊空白即長度不符 → q4 拒絕。
-- q11 只掃描 w 讀頭向左（條目不觸 x、y）；抵空白 → q13；q13 右移歸位 → q12 查詢。

-- 基本列表引理
theorem drop_eq_nil_len {α : Type} (n : Nat) (l : List α) (h : List.drop n l = []) :
      List.length l ≤ n := by
  induction n generalizing l with
  | zero =>
      rw [List.drop_zero] at h
      subst h
      simp
  | succ n ih =>
      cases l with
  | nil => simp
  | cons c r =>
      rw [show List.drop (n + 1) (c :: r) = List.drop n r from by simp [List.drop]] at h
      exact Nat.succ_le_succ (ih r h)

theorem drop_len_self {α : Type} (l : List α) : List.drop (List.length l) l = [] := by
  induction l with
  | nil => rfl
  | cons c r ih =>
      show List.drop (r.length + 1) (c :: r) = _
      rw [show List.drop (r.length + 1) (c :: r) = List.drop (r.length) r from by
        simp [List.drop]]
      exact ih

theorem take_len_self {α : Type} (l : List α) : List.take (List.length l) l = l := by
  induction l with
  | nil => rfl
  | cons c r ih =>
      show List.take (r.length + 1) (c :: r) = _
      rw [show List.take (r.length + 1) (c :: r) = c :: List.take (r.length) r from by
        simp [List.take]]
      rw [ih]

theorem take_append_last_eq {α : Type} (A : List α) (b : α) (s : List α) :
      List.take (List.length A + 1) (A ++ b :: s) = A ++ [b] := by
  induction A with
  | nil => rfl
  | cons a r ih =>
      rw [show List.take ((a :: r).length + 1) (a :: r ++ b :: s)
            = a :: List.take (r.length + 1) (r ++ b :: s) from by
              simp [List.length_cons, List.take]]
      rw [ih, ← List.cons_append]

theorem map_reverse_rev {α β : Type} (f : α → β) (l : List α) :
      (l.reverse.map f).reverse = l.map f := by
  induction l with
  | nil => rfl
  | cons a r ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, ih]
      simp

theorem takeBits_map_some (l : List Bool) : takeBits (List.map some l) = l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
      rw [show List.map some (a :: r) = some a :: List.map some r from rfl]
      rw [show takeBits (some a :: List.map some r) = a :: takeBits (List.map some r) from rfl]
      rw [ih]

theorem takeBits_map_some_append_none (l : List Bool) :
      takeBits (List.map some l ++ [none]) = l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
      rw [List.map_cons, List.cons_append]
      show takeBits (some a :: (List.map some r ++ [none])) = _
      rw [show takeBits (some a :: (List.map some r ++ [none])) =
            a :: takeBits (List.map some r ++ [none]) from rfl]
      rw [ih]

theorem takeBits_hd_tail (l : List Sym) : takeBits (hd l :: l.tail) = takeBits l := by
  cases l with
  | nil => rfl
  | cons a r => rfl

theorem drop_iter2 {α : Type} : ∀ (k : Nat) (l : List α),
      List.drop (k + 1) l = (List.drop k l).tail := by
  intro k
  induction k with
  | zero =>
      intro l
      cases l <;> simp [List.drop]
  | succ k ih =>
      intro l
      cases l with
      | nil => simp [List.drop]
      | cons c r =>
          rw [show List.drop (k + 1 + 1) (c :: r) = List.drop (k + 1) r from by simp [List.drop],
              show List.drop (k + 1) (c :: r) = List.drop k r from by simp [List.drop]]
          rw [ih r]

-- w 鏈結構引理
theorem wCfgC_left (xs : List Bool) : (wCfgC xs).left = List.map some (List.reverse xs) := rfl

theorem wCfgL_left (xs : List Bool) : ∀ (k : Nat),
      (wCfgL xs k).left = List.drop k (List.map some (List.reverse xs)) := by
  intro k
  induction k with
  | zero => rw [show (wCfgL xs 0 : Tape) = wCfgC xs from rfl, wCfgC_left, List.drop_zero]
  | succ k ih =>
      rw [← leftMove_wCfgL]
      show (leftMove (wCfgL xs k)).left = List.drop (k + 1) (List.map some (List.reverse xs))
      rw [show (leftMove (wCfgL xs k)).left = (wCfgL xs k).left.tail from rfl]
      rw [ih, ← drop_iter2]

theorem hd_map_some_drop (xs : List Bool) (k : Nat) (hlt : k < List.length xs) :
      ∃ (bit : Bool), hd (List.drop k (List.map some (List.reverse xs))) = some bit := by
  obtain ⟨bit, r, hr⟩ : ∃ bit r, List.drop k (List.reverse xs) = bit :: r := by
    refine List.exists_cons_of_ne_nil ?_
    intro heq
    have hle := drop_eq_nil_len k (List.reverse xs) heq
    rw [List.length_reverse] at hle
    omega
  rw [show List.drop k (List.map some (List.reverse xs))
        = List.map some (List.drop k (List.reverse xs)) from by rw [List.map_drop]]
  rw [hr, List.map_cons]
  exact ⟨bit, rfl⟩

theorem cur_wCfgL_some (xs : List Bool) (k : Nat) (hlt : k < List.length xs) :
      ∃ (bit : Bool), (wCfgL xs (k + 1)).cur = some bit := by
  obtain ⟨bit, hhd⟩ : ∃ bit : Bool,
      hd (List.drop k (List.map some (List.reverse xs))) = some bit := hd_map_some_drop xs k hlt
  rw [← leftMove_wCfgL]
  rw [show (leftMove (wCfgL xs k)).cur = hd (wCfgL xs k).left from rfl]
  rw [wCfgL_left]
  exact ⟨bit, hhd⟩

theorem cur_wCfgL_none_fin (xs : List Bool) :
      (wCfgL xs (List.length xs + 1)).cur = none := by
  rw [← leftMove_wCfgL]
  rw [show (leftMove (wCfgL xs (List.length xs))).cur =
        hd (wCfgL xs (List.length xs)).left from rfl]
  rw [wCfgL_left]
  rw [show List.length xs = List.length (List.map some (List.reverse xs)) from by
        rw [List.length_map, List.length_reverse]]
  rw [drop_len_self]
  exact (hd_nil_conj : hd ([] : List Sym) = none)

theorem reverse_snoc_none (ys : List (Option Bool)) (sym : Option Bool) :
    sym :: (List.reverse ys ++ [none]) = (List.reverse (ys ++ [sym])) ++ [none] := by
  simp

theorem wCfgR_chain (xs : List Bool) : ∀ (k : Nat), k ≤ List.length xs →
      (wCfgL xs (k + 1)).right =
        (List.take k (List.map some (List.reverse xs))).reverse ++ [none] := by
  intro k
  induction k with
  | zero =>
      intro hyp
      rw [← leftMove_wCfgL]
      show (leftMove (wCfgL xs 0)).right = _
      rw [show (leftMove (wCfgL xs 0)).right = (wCfgL xs 0).cur :: (wCfgL xs 0).right from rfl]
      show ((wCfgL xs 0).cur :: (wCfgL xs 0).right : List Sym) = _
      simp [wCfgL, wCfgC]
  | succ k ih =>
      intro hyp
      have hk : k ≤ List.length xs := by omega
      rw [← leftMove_wCfgL]
      show (leftMove (wCfgL xs (k + 1))).right = _
      rw [show (leftMove (wCfgL xs (k + 1))).right =
            (wCfgL xs (k + 1)).cur :: (wCfgL xs (k + 1)).right from rfl]
      rw [ih hk]
      have hcur : (wCfgL xs (k + 1)).cur =
          hd (List.drop k (List.map some (List.reverse xs))) := by
        rw [← leftMove_wCfgL]
        show (leftMove (wCfgL xs k)).cur = _
        rw [show (leftMove (wCfgL xs k)).cur = hd (wCfgL xs k).left from rfl]
        rw [wCfgL_left]
      rw [hcur]
      obtain ⟨sym, s, hbs⟩ : ∃ sym s,
          List.drop k (List.map some (List.reverse xs)) = sym :: s := by
        refine List.exists_cons_of_ne_nil ?_
        intro heq
        have hlen := drop_eq_nil_len k (List.map some (List.reverse xs)) heq
        rw [List.length_map, List.length_reverse] at hlen
        omega
      have hhd : hd (List.drop k (List.map some (List.reverse xs))) = sym :=
        congrArg hd hbs
      rw [hhd]
      have hlenV : List.length (List.map some (List.reverse xs)) = List.length xs := by
        rw [List.length_map, List.length_reverse]
      have hlenA : List.length (List.take k (List.map some (List.reverse xs))) = k := by
        rw [List.length_take, hlenV]
        omega
      have htake : List.take (k + 1) (List.map some (List.reverse xs))
          = List.take k (List.map some (List.reverse xs)) ++ [sym] := by
        conv =>
          lhs
          rw [show (k + 1) =
                (List.take k (List.map some (List.reverse xs))).length + 1 from by rw [hlenA]]
        conv =>
          lhs
          arg 2
          rw [← List.take_append_drop k (List.map some (List.reverse xs))]
        conv =>
          lhs
          rw [hbs]
        rw [take_append_last_eq]
      rw [htake, ← reverse_snoc_none]

theorem wStr_fin (xs : List Bool) :
      wStr (rightMove (wCfgL xs (List.length xs + 1))) = xs := by
  unfold wStr
  show takeBits ((rightMove (wCfgL xs (List.length xs + 1))).cur
      :: (rightMove (wCfgL xs (List.length xs + 1))).right) = _
  rw [show (rightMove (wCfgL xs (List.length xs + 1))).cur =
        hd (wCfgL xs (List.length xs + 1)).right from rfl,
      show (rightMove (wCfgL xs (List.length xs + 1))).right =
        (wCfgL xs (List.length xs + 1)).right.tail from rfl]
  rw [wCfgR_chain xs (List.length xs) (Nat.le_refl _)]
  rw [takeBits_hd_tail]
  have heqLen : List.length xs = List.length (List.map some (List.reverse xs)) := by
    rw [List.length_map, List.length_reverse]
  rw [heqLen, take_len_self]
  rw [map_reverse_rev some xs]
  exact takeBits_map_some_append_none xs

-- 轉換匹配引理（展開計算）
theorem np_cp {xp xr yp yr : List Bool} (b c : Bool) :
      step npProg
        { q := (0 : Nat), x := tapeAt xp (b :: xr), y := tapeAt yp (c :: yr), w := wCfgC yp } =
      { q := (0 : Nat), x := tapeAt (xp ++ [b]) xr, y := tapeAt (yp ++ [c]) yr,
        w := wCfgC (yp ++ [c]) } := by
  cases b <;> cases c
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp (false :: xr), y := tapeAt yp (false :: yr),
            w := wCfgC yp }) = some (npProg[0]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape, rightMove_tapeAt, rightMove_write_wCfgC]
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp (false :: xr), y := tapeAt yp (true :: yr),
            w := wCfgC yp }) = some (npProg[2]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape, rightMove_tapeAt, rightMove_write_wCfgC]
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp (true :: xr), y := tapeAt yp (false :: yr),
            w := wCfgC yp }) = some (npProg[1]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape, rightMove_tapeAt, rightMove_write_wCfgC]
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp (true :: xr), y := tapeAt yp (true :: yr),
            w := wCfgC yp }) = some (npProg[3]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape, rightMove_tapeAt, rightMove_write_wCfgC]

theorem np_xb {xp yp yr : List Bool} (b : Bool) :
      step npProg
        { q := (0 : Nat), x := tapeAt xp [], y := tapeAt yp (b :: yr), w := wCfgC yp } =
      { q := (4 : Nat), x := tapeAt xp [], y := tapeAt yp (b :: yr), w := wCfgC yp } := by
  cases b
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp [], y := tapeAt yp (false :: yr), w := wCfgC yp })
          = some (npProg[4]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape]
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp [], y := tapeAt yp (true :: yr), w := wCfgC yp })
          = some (npProg[5]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape]

theorem np_bx {xp xr : List Bool} (b : Bool) (yp : List Bool) :
      step npProg
        { q := (0 : Nat), x := tapeAt xp (b :: xr), y := tapeAt yp [], w := wCfgC yp } =
      { q := (4 : Nat), x := tapeAt xp (b :: xr), y := tapeAt yp [], w := wCfgC yp } := by
  cases b
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp (false :: xr), y := tapeAt yp [], w := wCfgC yp })
          = some (npProg[6]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape]
  · rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp (true :: xr), y := tapeAt yp [], w := wCfgC yp })
          = some (npProg[7]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
    simp [applyTrans, npProg, moveTape]

theorem np_bb {xp yp : List Bool} :
      step npProg
        { q := (0 : Nat), x := tapeAt xp [], y := tapeAt yp [], w := wCfgC yp } =
      { q := (11 : Nat), x := tapeAt xp [], y := tapeAt yp [], w := leftMove (wCfgC yp) } := by
  rw [step, show (firstMatch npProg
          { q := (0 : Nat), x := tapeAt xp [], y := tapeAt yp [], w := wCfgC yp })
          = some (npProg[8]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, wCfgC]]
  simp [applyTrans, npProg, moveTape]

theorem np_walk {x₀ y₀ : List Bool} {w : Tape} (bit : Bool)
      (hw : w.cur = some bit) :
      step npProg
        { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w } =
      { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := leftMove w } := by
  rw [step]
  cases bit
  · rw [show (firstMatch npProg
          { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w })
          = some (npProg[9]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, hw]]
    simp [applyTrans, npProg, moveTape]
  · rw [show (firstMatch npProg
          { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w })
          = some (npProg[10]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, hw]]
    simp [applyTrans, npProg, moveTape]

theorem np_q11end {x₀ y₀ : List Bool} {w : Tape} (hw : w.cur = none) :
      step npProg
        { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w } =
      { q := (13 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w } := by
  rw [step, show (firstMatch npProg
          { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w }) =
          some (npProg[11]) from by
        simp [firstMatch, enabled, optMatch, npProg, tapeAt, hd, hw]]
  simp [applyTrans, npProg, moveTape]

theorem np_q13 (x₀ y₀ : List Bool) (w : Tape) :
      step npProg { q := (13 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w } =
      { q := (12 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := rightMove w } := by
  rw [step, show (firstMatch npProg
          { q := (13 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := w })
          = some (npProg[12]) from by
        simp [firstMatch, enabled, optMatch, npProg]]
  simp [applyTrans, npProg, moveTape]

-- 同步複製鏈
theorem runO_sync {x₀ y₀ : List Bool} :
      ∀ (t : Nat) (xp xr yp yr : List Bool),
      x₀ = xp ++ xr → y₀ = yp ++ yr →
      List.length xp = t → List.length yp = t →
      runO npOp diagB t (initConfig x₀ y₀) =
        { q := (0 : Nat), x := tapeAt xp xr, y := tapeAt yp yr, w := wCfgC yp } := by
  intro t xp xr yp yr hx hy hpq hpr
  induction t generalizing xp xr yp yr with
  | zero =>
      have hxp : xp = [] := List.eq_nil_of_length_eq_zero hpq
      have hyp : yp = [] := List.eq_nil_of_length_eq_zero hpr
      subst hxp
      subst hyp
      rw [hx, hy]
      unfold initConfig
      rw [show ([] ++ xr : List Bool) = xr from rfl,
          show ([] ++ yr : List Bool) = yr from rfl,
          ofStr_eq_tapeAt, ofStr_eq_tapeAt,
          show (ofStr [] : Tape) = wCfgC [] from by rw [ofStr_eq_tapeAt, wCfgC_eq]]
      rfl
  | succ t ih =>
      obtain ⟨xs₁, b, hxp⟩ : ∃ xs₁ b, xp = xs₁ ++ [b] := by
        refine exists_append_last xp ?_
        intro heq
        rw [heq, List.length_nil] at hpq
        omega
      obtain ⟨ys₁, c, hyp⟩ : ∃ ys₁ c, yp = ys₁ ++ [c] := by
        refine exists_append_last yp ?_
        intro heq
        rw [heq, List.length_nil] at hpr
        omega
      have hsx : List.length xs₁ = t := by
        rw [hxp] at hpq
        rw [List.length_append, List.length_singleton] at hpq
        omega
      have hsy : List.length ys₁ = t := by
        rw [hyp] at hpr
        rw [List.length_append, List.length_singleton] at hpr
        omega
      have hx₂ : x₀ = xs₁ ++ ([b] ++ xr) := by
        rw [hx, hxp, List.append_assoc]
      have hy₂ : y₀ = ys₁ ++ ([c] ++ yr) := by
        rw [hy, hyp, List.append_assoc]
      rw [runO_succ _ _ _ _]
      rw [ih xs₁ ([b] ++ xr) ys₁ ([c] ++ yr) hx₂ hy₂ hsx hsy]
      rw [hxp, hyp]
      rw [show ([b] ++ xr : List Bool) = b :: xr from rfl,
          show ([c] ++ yr : List Bool) = c :: yr from rfl]
      rw [stepO_neQ (show (({ q := (0 : Nat), x := tapeAt xs₁ (b :: xr), y := tapeAt ys₁ (c :: yr), w := wCfgC ys₁ } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
      rw [show (npOp.prog) = npProg from rfl]
      exact np_cp b c

-- 接受路徑鏈（假設 |x₀| = |y₀|）
theorem runO_chainA {x₀ y₀ : List Bool} (hlen : List.length x₀ = List.length y₀) :
      ∀ (k : Nat), k ≤ List.length y₀ →
      runO npOp diagB (List.length y₀ + 1 + k) (initConfig x₀ y₀) =
        { q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := wCfgL y₀ (k + 1) } := by
  intro k
  induction k with
  | zero =>
      intro hyp
      rw [Nat.add_zero]
      rw [runO_succ _ _ _ _]
      rw [runO_sync _ x₀ [] y₀ [] (by rw [List.append_nil]) (by rw [List.append_nil])
            (by rw [hlen]) (by rfl)]
      rw [stepO_neQ (show (({ q := (0 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := wCfgC y₀ } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
      rw [show (npOp.prog) = npProg from rfl]
      rw [np_bb]
      rw [show (wCfgL y₀ (0 + 1) : Tape) = leftMove (wCfgC y₀) from rfl]
  | succ k ih =>
      intro hyp
      obtain ⟨bit, hcur⟩ : ∃ (bit : Bool), (wCfgL y₀ (k + 1)).cur = some bit :=
        cur_wCfgL_some y₀ k (by omega)
      have hstep : runO npOp diagB ((List.length y₀ + 1) + (k + 1)) (initConfig x₀ y₀) =
          stepO npOp diagB (runO npOp diagB ((List.length y₀ + 1) + k) (initConfig x₀ y₀)) := by
        rw [← Nat.add_assoc (List.length y₀ + 1) k 1]
        exact runO_succ _ _ _ _
      rw [hstep, ih (by omega)]
      rw [stepO_neQ (show (({ q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := wCfgL y₀ (k + 1) } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
      rw [show (npOp.prog) = npProg from rfl]
      rw [np_walk bit hcur, leftMove_wCfgL]

-- 完整接受路徑：到查詢結束
theorem runO_accept {x₀ y₀ : List Bool} (hlen : List.length x₀ = List.length y₀) :
      runO npOp diagB ((List.length y₀ + 1 + List.length y₀) + 3) (initConfig x₀ y₀) =
        { q := (if (diagB y₀ = true) then (1 : Nat) else (4 : Nat)),
          x := tapeAt x₀ [], y := tapeAt y₀ [],
          w := rightMove (wCfgL y₀ (List.length y₀ + 1)) } := by
  rw [runO_succ _ _ _ _, runO_succ _ _ _ _, runO_succ _ _ _ _]
  rw [runO_chainA hlen (List.length y₀) (Nat.le_refl _)]
  rw [stepO_neQ (show (({ q := (11 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := wCfgL y₀ (List.length y₀ + 1) } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
  rw [show (npOp.prog) = npProg from rfl,
      np_q11end (cur_wCfgL_none_fin y₀)]
  rw [stepO_neQ (show (({ q := (13 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := wCfgL y₀ (List.length y₀ + 1) } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
  rw [show (npOp.prog) = npProg from rfl, np_q13]
  rw [stepO, if_pos (show (({ q := (12 : Nat), x := tapeAt x₀ [], y := tapeAt y₀ [], w := rightMove (wCfgL y₀ (List.length y₀ + 1)) } : Config).q == npOp.qQ) = true from by unfold npOp; exact rfl)]
  rw [show (wStr (rightMove (wCfgL y₀ (List.length y₀ + 1)))) = y₀ from wStr_fin y₀]
  rw [show (npOp.qT) = (1 : Nat) from rfl, show (npOp.qF) = (4 : Nat) from rfl]

-- 全路徑停機
theorem all_halt : ∀ (x y : List Bool), HaltedO npOp diagB
      (runO npOp diagB (List.length x + List.length y + 9) (initConfig x y)) := by
  intro x y
  by_cases hlt : List.length x < List.length y
  · obtain ⟨b, s, hd⟩ : ∃ b s, List.drop (List.length x) y = b :: s := by
      refine List.exists_cons_of_ne_nil ?_
      intro heq2
      have hlen := drop_eq_nil_len (List.length x) y heq2
      omega
    obtain ⟨g, hg⟩ : ∃ g, List.length x + List.length y + 9 = (List.length x + 1) + g := ⟨List.length y + 8, by omega⟩
    have hkey : runO npOp diagB (List.length x + 1) (initConfig x y) =
        { q := (4 : Nat), x := tapeAt x [],
          y := tapeAt (List.take (List.length x) y) (b :: s),
          w := wCfgC (List.take (List.length x) y) } := by
      rw [runO_succ _ _ _ _]
      rw [runO_sync (List.length x) x [] (List.take (List.length x) y)
            (List.drop (List.length x) y) (by rw [List.append_nil])
            (by rw [List.take_append_drop]) (by rfl)
            (by rw [List.length_take]; omega)]
      rw [hd]
      rw [stepO_neQ (show (({ q := (0 : Nat), x := tapeAt x [], y := tapeAt (List.take (List.length x) y) (b :: s), w := wCfgC (List.take (List.length x) y) } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
      rw [show (npOp.prog) = npProg from rfl, np_xb b]
    have halt4 : HaltedO npOp diagB
        (runO npOp diagB (List.length x + 1) (initConfig x y)) := by
      rw [hkey]
      exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
             by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
    rw [hg, runO_stall (List.length x + 1) g halt4]
    exact halt4
  by_cases hgt : List.length y < List.length x
  · obtain ⟨b, s, hd⟩ : ∃ b s, List.drop (List.length y) x = b :: s := by
      refine List.exists_cons_of_ne_nil ?_
      intro heq2
      have hlen := drop_eq_nil_len (List.length y) x heq2
      omega
    obtain ⟨g, hg⟩ : ∃ g, List.length x + List.length y + 9 = (List.length y + 1) + g := ⟨List.length x + 8, by omega⟩
    have hkey : runO npOp diagB (List.length y + 1) (initConfig x y) =
        { q := (4 : Nat), x := tapeAt (List.take (List.length y) x) (b :: s),
          y := tapeAt y [], w := wCfgC y } := by
      rw [runO_succ _ _ _ _]
      rw [runO_sync (List.length y) (List.take (List.length y) x)
            (List.drop (List.length y) x) y [] (by rw [List.take_append_drop])
            (by rw [List.append_nil]) (by rw [List.length_take]; omega) (by rfl)]
      rw [hd]
      rw [stepO_neQ (show (({ q := (0 : Nat), x := tapeAt (List.take (List.length y) x) (b :: s), y := tapeAt y [], w := wCfgC y } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
      rw [show (npOp.prog) = npProg from rfl, np_bx b y]
    have halt4 : HaltedO npOp diagB
        (runO npOp diagB (List.length y + 1) (initConfig x y)) := by
      rw [hkey]
      exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
             by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
    rw [hg, runO_stall (List.length y + 1) g halt4]
    exact halt4
  · have heq : List.length x = List.length y := by omega
    obtain ⟨g, hg⟩ : ∃ g,
        List.length x + List.length y + 9 =
          ((List.length y + 1 + List.length y) + 3) + g :=
      ⟨5, by rw [← heq]; omega⟩
    have hhalt : HaltedO npOp diagB
        (runO npOp diagB ((List.length y + 1 + List.length y) + 3) (initConfig x y)) := by
      rw [runO_accept heq]
      by_cases hb : (diagB y = true)
      · rw [hb]
        exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
               by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
      · rw [bool_eq_false_of_ne_true hb]
        exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
               by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
    have hcfg : runO npOp diagB (List.length x + List.length y + 9) (initConfig x y) =
        { q := (if (diagB y = true) then (1 : Nat) else (4 : Nat)),
          x := tapeAt x [], y := tapeAt y [],
          w := rightMove (wCfgL y (List.length y + 1)) } := by
      rw [hg, runO_stall _ _ hhalt]
      exact runO_accept heq
    rw [hcfg]
    by_cases hb : (diagB y = true)
    · rw [hb]
      exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
             by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
    · rw [bool_eq_false_of_ne_true hb]
      exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
             by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩

-- 接受條件刻畫：L_len x = true ↔ 存在接受憑證
theorem np_accept : ∀ x, L_len x = true ↔
      ∃ y, y.length ≤ timeB 9 1 x.length ∧
        ((runO npOp diagB (timeB 9 1 (List.length x + List.length y)) (initConfig x y)).q == (1 : Nat)) := by
  intro x
  -- 大界 = 小界：`all_halt` 於 `|x|+|y|+9` 停機，再多給時間不變（`runO_stall`）
  have hconv {y : List Bool} : runO npOp diagB (timeB 9 1 (List.length x + List.length y))
        (initConfig x y) =
      runO npOp diagB (List.length x + List.length y + 9) (initConfig x y) := by
    obtain ⟨g, hg⟩ : ∃ g, timeB 9 1 (List.length x + List.length y)
        = (List.length x + List.length y + 9) + g :=
      ⟨timeB 9 1 (List.length x + List.length y) - (List.length x + List.length y + 9), by
        have : List.length x + List.length y + 9 ≤ timeB 9 1 (List.length x + List.length y) := by
          unfold timeB; rw [Nat.pow_one]; omega
        omega⟩
    rw [hg, runO_stall _ _ (all_halt x y)]
  refine Iff.intro ?_ ?_
  ·
      intro hL
      have hex : ∃ w, List.length w = List.length x ∧ diagB w = true := by
        rw [L_len] at hL
        by_cases hc : (∃ w, List.length w = List.length x ∧ diagB w = true)
        · exact hc
        · exact absurd hL (by simp [hc])
      obtain ⟨w, hwlen, hwtrue⟩ := hex
      obtain ⟨g, hg⟩ : ∃ g, List.length x + List.length w + 9 =
          ((List.length w + 1 + List.length w) + 3) + g :=
        ⟨5, by rw [← hwlen]; omega⟩
      have haltS : HaltedO npOp diagB
          (runO npOp diagB ((List.length w + 1 + List.length w) + 3) (initConfig x w)) := by
        rw [runO_accept hwlen.symm]
        by_cases hb : (diagB w = true)
        · rw [hb]
          exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
                 by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
        · rw [bool_eq_false_of_ne_true hb]
          exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
                 by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
      have acceptw : ((runO npOp diagB (List.length x + List.length w + 9)
          (initConfig x w)).q == (1 : Nat)) := by
        rw [hg, runO_stall ((List.length w + 1 + List.length w) + 3) g haltS]
        rw [runO_accept hwlen.symm]
        rw [hwtrue]
        exact rfl
      exact ⟨w, by rw [hwlen]; unfold timeB; rw [Nat.pow_one]; omega,
        by rw [hconv]; exact acceptw⟩
  ·
      intro hhex
      obtain ⟨y, _, hacc⟩ := hhex
      rw [hconv] at hacc
      by_cases hlt : List.length x < List.length y
      · obtain ⟨b, s, hd⟩ : ∃ b s, List.drop (List.length x) y = b :: s := by
          refine List.exists_cons_of_ne_nil ?_
          intro heq2
          have hlen := drop_eq_nil_len (List.length x) y heq2
          omega
        obtain ⟨g, hg⟩ : ∃ g, List.length x + List.length y + 9 = (List.length x + 1) + g := ⟨List.length y + 8, by omega⟩
        have hkey : runO npOp diagB (List.length x + 1) (initConfig x y) =
            { q := (4 : Nat), x := tapeAt x [],
              y := tapeAt (List.take (List.length x) y) (b :: s),
              w := wCfgC (List.take (List.length x) y) } := by
          rw [runO_succ _ _ _ _]
          rw [runO_sync (List.length x) x [] (List.take (List.length x) y)
                (List.drop (List.length x) y) (by rw [List.append_nil])
                (by rw [List.take_append_drop]) (by rfl)
                (by rw [List.length_take]; omega)]
          rw [hd]
          rw [stepO_neQ (show (({ q := (0 : Nat), x := tapeAt x [], y := tapeAt (List.take (List.length x) y) (b :: s), w := wCfgC (List.take (List.length x) y) } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
          rw [show (npOp.prog) = npProg from rfl, np_xb b]
        have halt4 : HaltedO npOp diagB
            (runO npOp diagB (List.length x + 1) (initConfig x y)) := by
          rw [hkey]
          exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
                 by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
        rw [hg, runO_stall (List.length x + 1) g halt4] at hacc
        rw [hkey] at hacc
        rw [show (({ q := (4 : Nat), x := tapeAt x [], y := tapeAt (List.take (List.length x) y) (b :: s), w := wCfgC (List.take (List.length x) y) } : Config).q == (1 : Nat)) = false from rfl] at hacc
        exact absurd hacc (by simp)
      by_cases hgt : List.length y < List.length x
      · obtain ⟨b, s, hd⟩ : ∃ b s, List.drop (List.length y) x = b :: s := by
          refine List.exists_cons_of_ne_nil ?_
          intro heq2
          have hlen := drop_eq_nil_len (List.length y) x heq2
          omega
        obtain ⟨g, hg⟩ : ∃ g, List.length x + List.length y + 9 = (List.length y + 1) + g := ⟨List.length x + 8, by omega⟩
        have hkey : runO npOp diagB (List.length y + 1) (initConfig x y) =
            { q := (4 : Nat), x := tapeAt (List.take (List.length y) x) (b :: s),
              y := tapeAt y [], w := wCfgC y } := by
          rw [runO_succ _ _ _ _]
          rw [runO_sync (List.length y) (List.take (List.length y) x)
                (List.drop (List.length y) x) y [] (by rw [List.take_append_drop])
                (by rw [List.append_nil]) (by rw [List.length_take]; omega) (by rfl)]
          rw [hd]
          rw [stepO_neQ (show (({ q := (0 : Nat), x := tapeAt (List.take (List.length y) x) (b :: s), y := tapeAt y [], w := wCfgC y } : Config).q == npOp.qQ) = false from by unfold npOp; exact rfl)]
          rw [show (npOp.prog) = npProg from rfl, np_bx b y]
        have halt4 : HaltedO npOp diagB
            (runO npOp diagB (List.length y + 1) (initConfig x y)) := by
          rw [hkey]
          exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
                 by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
        rw [hg, runO_stall (List.length y + 1) g halt4] at hacc
        rw [hkey] at hacc
        rw [show (({ q := (4 : Nat), x := tapeAt (List.take (List.length y) x) (b :: s), y := tapeAt y [], w := wCfgC y } : Config).q == (1 : Nat)) = false from rfl] at hacc
        exact absurd hacc (by simp)
      · have heq : List.length x = List.length y := by omega
        have hcfg : runO npOp diagB (List.length x + List.length y + 9) (initConfig x y) =
            { q := (if (diagB y = true) then (1 : Nat) else (4 : Nat)),
              x := tapeAt x [], y := tapeAt y [],
              w := rightMove (wCfgL y (List.length y + 1)) } := by
          obtain ⟨g, hg⟩ : ∃ g,
              List.length x + List.length y + 9 =
                ((List.length y + 1 + List.length y) + 3) + g :=
            ⟨5, by rw [← heq]; omega⟩
          have hhalt : HaltedO npOp diagB
              (runO npOp diagB ((List.length y + 1 + List.length y) + 3) (initConfig x y)) := by
            rw [runO_accept heq]
            by_cases hb : (diagB y = true)
            · rw [hb]
              exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
                     by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
            · rw [bool_eq_false_of_ne_true hb]
              exact ⟨by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg],
                     by simp [HaltedO, npOp, firstMatch, enabled, optMatch, npProg]⟩
          rw [hg, runO_stall _ _ hhalt]
          exact runO_accept heq
        rw [hcfg] at hacc
        by_cases hb : (diagB y = true)
        · rw [hb] at hacc
          rw [L_len]
          refine if_pos ⟨y, ?_, hb⟩
          rw [← heq]
        · rw [bool_eq_false_of_ne_true hb] at hacc
          simp at hacc

-- 主定理
theorem inNP_diagB_Llen : InNP_rel diagB L_len :=
  ⟨npOp, 9, 1, by
      intro x y
      obtain ⟨g, hg⟩ : ∃ g, timeB 9 1 (List.length x + List.length y) =
          (List.length x + List.length y + 9) + g :=
        ⟨timeB 9 1 (List.length x + List.length y) - (List.length x + List.length y + 9), by
          have : List.length x + List.length y + 9 ≤ timeB 9 1 (List.length x + List.length y) := by
            unfold timeB; rw [Nat.pow_one]; omega
          omega⟩
      rw [hg, runO_stall _ _ (all_halt x y)]
      exact all_halt x y,
      np_accept⟩

/-- **BGS 分離部分**：存在 oracle `B` 與語言 `L` 使 `L ∈ NP^B` 且 `L ∉ P^B` -/
theorem BGS_separation : ∃ (B : Oracle) (L : Language), InNP_rel B L ∧ ¬ InP_rel B L :=
  ⟨diagB, L_len, inNP_diagB_Llen, not_inP_diag⟩

#print axioms PNPFrontier.BGS_separation

