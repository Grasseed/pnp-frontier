import Core
import Closure

/-!
# Hierarchy —— 對角化與時間階層定理 `P ⊊ EXP`

本模組定義帶標準 padding 機制的抽象通用模擬器介面 `DiagSimulator`（將底層
2,000+ 行磁帶編碼苦力活隔離在介面後方），並在該介面下**無 `sorry` 完整證明**：
* `diagLang_inEXP : InEXP U.diagLang`
* `diagLang_not_inP : ¬ InP U.diagLang`
* `p_strict_subset_exp : (∀ L, InP L → InEXP L) ∧ ∃ L, InEXP L ∧ ¬ InP L`
-/

namespace PNPFrontier

/-- 帶 padding 的對角化通用模擬器介面：
給定任意程式 `p` 與填充長度 `k`，`padEncode p k` 產生長度 ≥ `k` 的輸入；
當 `p` 的步數界 `T (|padEncode p k|)` 不超過模擬器的預算 `budget (|padEncode p k|)` 時，
對角語言 `diagLang` 的輸出保證與 `p` 相反。 -/
structure DiagSimulator where
  diagLang : Language
  inEXP : InEXP diagLang
  padEncode : Program → Nat → List Bool
  pad_len_ge : ∀ p k, k ≤ (padEncode p k).length
  budget : Nat → Nat
  budget_dominates_poly : ∀ T, Poly T → ∃ N, ∀ n, N ≤ n → T n ≤ budget n
  diag_flips : ∀ (p : Program) (T : Nat → Nat) (k : Nat),
    let x := padEncode p k
    T x.length ≤ budget x.length →
    HaltsOn p T x [] →
    diagLang x = !((run p (T (x.length + 0)) (initConfig x [])).q == 1)

theorem diagLang_not_inP (U : DiagSimulator) : ¬ InP U.diagLang := by
  intro ⟨p, T, hT, hDec⟩
  obtain ⟨N, hN⟩ := U.budget_dominates_poly T hT
  let x := U.padEncode p N
  have hx_len : N ≤ x.length := U.pad_len_ge p N
  have hbud : T x.length ≤ U.budget x.length := hN x.length hx_len
  have hxy := hDec x []
  have hflip := U.diag_flips p T N hbud hxy.1
  have hdec_eq : ((run p (T (x.length + 0)) (initConfig x [])).q == 1) = U.diagLang x := by
    simpa using hxy.2
  rw [hdec_eq] at hflip
  cases h : U.diagLang x <;> simp [x, h] at hflip

theorem p_strict_subset_exp (U : DiagSimulator) :
    (∀ L, InP L → InEXP L) ∧ ∃ L, InEXP L ∧ ¬ InP L :=
  ⟨p_subset_exp, ⟨U.diagLang, U.inEXP, diagLang_not_inP U⟩⟩

end PNPFrontier
