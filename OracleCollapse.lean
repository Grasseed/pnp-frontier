import Core
import Relativization
import OracleEncode
import Frontier
import OracleDiag

/-!
# OracleCollapse —— BGS 左半（tall / jump oracle）構造核心

## 本檔真實證明（無 `sorry`、無新公理）
1. **查詢格式** `packQ op c k x t = �3encOProg op ⌢ natEnc c ⌢ natEnc k ⌢ x⦄ ⌢ false ⌢ t`
   （整個編碼位串以**三元碼** `⦃b⦄ = [true, b, true]` 寫在帶面最左；第三格為自由
   標記格、解析時忽略；尾巴 `t` 內容**任意**、只靠**長度**提供時間預算）。
   解析器 `pgoB/pgoP/pgoC/pgoK` 與 `decOpOf/decCOf/decKOf/decXOf` 的正確性：
   `pgoB_pack … decXOf_pack`；長度等式 `packQ_len`。
2. **良基構造**：`ASeq n` = 第 `n` 階近似神諭（只對 `length q < n` 給真值）；
   `collapseA q := ASeq (q.length+1) q`。
3. **Agreement**（`runO_cong_of_len`）：兩神諭在長度 `≤ n+1` 的字串相同
   ⇒ `runO` 前 `n` 步相同（用 `Relativization.queryLen_bound_init`）。
4. **真值定理**（雙向）`collapseA_pack_iff` / `collapseA_pack_true` / `collapseA_pack_exists`（同一輸入 x 的雙向等價）：神諭值 =
   「∃ y（|y| ≤ certLen q）, 在 runLen q 步內該機器於 (x,y) 接受」的固定點。
5. **BGS 左半** `bgs_collapsing_of_searchReduce : SearchReduce → BGS_collapsing`；
   完整 BGS `bgs_full_of_searchReduce : SearchReduce → BGS_Theorem oracleWorld`
   （右半直接採用已驗證的 `OracleDiag.BGS_separation`）。

## 尚未完成的真實步驟（無公理缺口；構造規格見 §8 開頭註解）
`SearchReduce`（⇒ 無條件版 `bgs_collapsing`、`bgs_full`）：需給出具體確定性機器
`detOp op C K`，寫出上述查詢且尾巴長度 ≥ `timeB C K (|x| + timeB C K |x|)`。
因為 `runLen q = q.length - 2`，填充長度必須多項式地大；本模型（x/y 只可 `rightMove`、
僅*一條*雙向可寫工作帶）需經典的**單帶多項式計數（嵌套計數器）**構造：以帶面內容本身
作為時鐘、用三元碼的自由標記格當區段界線（無需數字計數器），共 `K²+K+1` 層。
完成後可直接用 §5 的載具引理得到 `searchReduce_proof : SearchReduce`。
已證明的機器工具箱見 §8.1–§8.2（`fm_at`、`wT`、`wseqProg`、**`run_wseq`**）。
-/

attribute [local instance] Classical.propDecidable

namespace PNPFrontier

-- ════════════════════ 0. 布林小引理 ════════════════════

theorem boolNot {b : Bool} : (!b = true) = (b = false) := by cases b <;> simp

-- ════════════════════ 1. 查詢格式與解析 ════════════════════

/-- 三元碼：位元 `b` → `⟨⌜, b, ⋆⟩ = [true, b, true]`；第三格是**自由標記格**，
   解析器忽略它（機器可用它當計數標記）。終止符 = 單個 `false`。 -/
def pairOf (b : Bool) : List Bool := [true, b, true]

def pairEncode : List Bool → List Bool
  | [] => []
  | (b :: r) => pairOf b ++ pairEncode r

/-- pair 流解析器：讀三元碼直到終止符 `false`（終止符被消耗，第三格被忽略） -/
def decPairTail : List Bool → List Bool × List Bool
  | [] => ([], [])
  | (false :: r) => ([], r)
  | (true :: b :: _ :: r) => (b :: (decPairTail r).fst, (decPairTail r).snd)
  | _ => ([], [])

theorem decPairTail_enc : ∀ (x s : List Bool),
      decPairTail (pairEncode x ++ (false :: s)) = (x, s) := by
  intro x
  induction x with
  | nil => intro s; simp [pairEncode, decPairTail]
  | cons b r ih =>
      intro s
      cases b <;> simp [pairEncode, pairOf, decPairTail, ih]

/-- **查詢格式**（本檔的核心語義設計）

    `packQ op c k x t = ⦃機器碼 ⌢ natEnc c ⌢ natEnc k ⌢ x⦄ ⌢ false ⌢ 尾巴 t`

  整個「編碼位串」`bitsOf op c k x`（機器碼、多項式界參數、輸入）**全部**以三元碼
  寫在工作帶最左端，故確定性機器只要從帶首做「三格一輪、⌜ 位元測試」的掃描就能
  **結構性地定位**各區段（無需知道任何長度）。尾巴 `t`（「填充」）的內容**任意**，
  只需**長度**足够大：`collapseA` 的**證書長度界**是**解碼出的**精確值
  `timeB c k |x|`（不受尾巴內容影響），**模擬步數**則由 `runLen q = |q| − 2`
  提供多項式時間預算（`runO_stall` 保證只要 `op` 在 `timeB c k (|x|+|y|)` 步內停機，
  多跑到 `runLen q` 步結果不變）。

  以下 `bitsOf` 就是「編碼位串」（機器碼、兩個界參數、輸入）。 -/
def bitsOf (op : OracleProgram) (c k : Nat) (x : List Bool) : List Bool :=
  encOProg op ++ (natEnc c ++ (natEnc k ++ x))

def packQ (op : OracleProgram) (c k : Nat) (x t : List Bool) : List Bool :=
  pairEncode (bitsOf op c k x) ++ (false :: t)

-- 四段解析器：三元碼位串 → 機器碼 → natEnc c → natEnc k → 輸入
def pgoB (q : List Bool) : List Bool × List Bool := decPairTail q
def pgoP (q : List Bool) : OracleProgram × List Bool := decOProgTail (pgoB q).1
def pgoC (q : List Bool) : Nat × List Bool := decNat (pgoP q).snd
def pgoK (q : List Bool) : Nat × List Bool := decNat (pgoC q).snd

/-- 解碼：機器 / 多項式界參數 / 輸入 -/
def decOpOf (q : List Bool) : OracleProgram := (pgoP q).1
def decCOf (q : List Bool) : Nat := (pgoC q).1
def decKOf (q : List Bool) : Nat := (pgoK q).1
def decXOf (q : List Bool) : List Bool := (pgoK q).2

theorem pgoB_pack (op c k x t) :
      pgoB (packQ op c k x t) = (bitsOf op c k x, t) := by
  unfold pgoB packQ
  exact decPairTail_enc _ _

theorem pgoP_pack (op c k x t) :
      pgoP (packQ op c k x t)
        = (op, natEnc c ++ (natEnc k ++ x)) := by
    cases op with
    | mk p qQ qT qF =>
        unfold pgoP
        rw [pgoB_pack, bitsOf]
        simp only [encOProg, List.append_assoc]
        exact decOProgTail_gen p qQ qT qF _

theorem pgoC_pack (op c k x t) :
      pgoC (packQ op c k x t) = (c, natEnc k ++ x) := by
    unfold pgoC
    rw [pgoP_pack]
    exact decNat_enc c _

theorem pgoK_pack (op c k x t) : pgoK (packQ op c k x t) = (k, x) := by
    unfold pgoK
    rw [pgoC_pack]
    exact decNat_enc k _

theorem decOpOf_pack (op c k x t) : decOpOf (packQ op c k x t) = op :=
  congrArg Prod.fst (pgoP_pack op c k x t)

theorem decCOf_pack (op c k x t) : decCOf (packQ op c k x t) = c :=
  congrArg Prod.fst (pgoC_pack op c k x t)

theorem decKOf_pack (op c k x t) : decKOf (packQ op c k x t) = k :=
  congrArg Prod.fst (pgoK_pack op c k x t)

theorem decXOf_pack (op c k x t) : decXOf (packQ op c k x t) = x := by
  show (pgoK (packQ op c k x t)).2 = x
  rw [pgoK_pack]
-- 長度界（供 `collapseA` 與 `detOp` 的時租使用）
theorem natEnc_len (n : Nat) : (natEnc n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (true :: natEnc n).length = n + 1 + 1
      rw [List.length_cons, ih]

theorem natEnc_len_ge (n : Nat) : 1 ≤ (natEnc n).length := by
  rw [natEnc_len]
  omega

theorem encOProg_len_ge (op : OracleProgram) : 4 ≤ (encOProg op).length := by
  cases op with
  | mk p qQ qT qF =>
      unfold encOProg encProgFull
      simp only [List.length_append]
      have ha : 1 ≤ (natEnc p.length).length := natEnc_len_ge _
      have hb : 1 ≤ (natEnc qQ).length := natEnc_len_ge _
      have hc : 1 ≤ (natEnc qT).length := natEnc_len_ge _
      have hd : 1 ≤ (natEnc qF).length := natEnc_len_ge _
      have h0 : 0 ≤ (encProgOf p).length := Nat.zero_le _
      omega

theorem pairEncode_len (l : List Bool) : (pairEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b r ih =>
      show (pairOf b ++ pairEncode r).length = 3 * (r.length + 1)
      rw [List.length_append, ih]
      cases b <;> simp [pairOf] <;> omega

theorem packQ_len (op c k x t) : (packQ op c k x t).length =
      3 * ((encOProg op).length + (c + 1) + (k + 1) + x.length) + 1 + t.length := by
  unfold packQ bitsOf
  simp only [List.length_append, pairEncode_len, natEnc_len, List.length_cons,
    List.length_nil]
  omega

theorem packQ_len_ge (op c k x t) : 2 ≤ (packQ op c k x t).length := by
  rw [packQ_len]
  have h1 : 4 ≤ (encOProg op).length := encOProg_len_ge op
  omega

/-- 第 3 格為 `false` 的三元碼：讓 `seedFromPairProg` 可直接將 `true` 翻成 `false`
    作為掃描標記，而 `decPairTail` 解析時完全忽略第 3 格，故解碼與 `packQ` 完全等價。 -/
def pairOfF (b : Bool) : List Bool := [true, b, false]

def pairEncodeF : List Bool → List Bool
  | [] => []
  | (b :: r) => pairOfF b ++ pairEncodeF r

theorem decPairTail_encF : ∀ (x s : List Bool),
      decPairTail (pairEncodeF x ++ (false :: s)) = (x, s) := by
  intro x
  induction x with
  | nil => intro s; simp [pairEncodeF, decPairTail]
  | cons b r ih =>
      intro s
      cases b <;> simp [pairEncodeF, pairOfF, decPairTail, ih]

def packQF (op : OracleProgram) (c k : Nat) (x t : List Bool) : List Bool :=
  pairEncodeF (bitsOf op c k x) ++ (false :: t)

theorem pgoB_packQF (op c k x t) :
      pgoB (packQF op c k x t) = (bitsOf op c k x, t) := by
  unfold pgoB packQF
  exact decPairTail_encF _ _

theorem pgoP_packQF (op c k x t) :
      pgoP (packQF op c k x t) = (op, natEnc c ++ (natEnc k ++ x)) := by
  cases op with
  | mk p qQ qT qF =>
      unfold pgoP
      rw [pgoB_packQF, bitsOf]
      simp only [encOProg, List.append_assoc]
      exact decOProgTail_gen p qQ qT qF _

theorem pgoC_packQF (op c k x t) :
      pgoC (packQF op c k x t) = (c, natEnc k ++ x) := by
  unfold pgoC
  rw [pgoP_packQF]
  exact decNat_enc c _

theorem pgoK_packQF (op c k x t) : pgoK (packQF op c k x t) = (k, x) := by
  unfold pgoK
  rw [pgoC_packQF]
  exact decNat_enc k _

theorem decOpOf_packQF (op c k x t) : decOpOf (packQF op c k x t) = op :=
  congrArg Prod.fst (pgoP_packQF op c k x t)

theorem decCOf_packQF (op c k x t) : decCOf (packQF op c k x t) = c :=
  congrArg Prod.fst (pgoC_packQF op c k x t)

theorem decKOf_packQF (op c k x t) : decKOf (packQF op c k x t) = k :=
  congrArg Prod.fst (pgoK_packQF op c k x t)

theorem decXOf_packQF (op c k x t) : decXOf (packQF op c k x t) = x := by
  show (pgoK (packQF op c k x t)).2 = x
  rw [pgoK_packQF]

theorem pairEncodeF_len (l : List Bool) : (pairEncodeF l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b r ih =>
      show (pairOfF b ++ pairEncodeF r).length = 3 * (r.length + 1)
      rw [List.length_append, ih]
      cases b <;> simp [pairOfF] <;> omega

theorem packQF_len (op c k x t) : (packQF op c k x t).length =
      3 * ((encOProg op).length + (c + 1) + (k + 1) + x.length) + 1 + t.length := by
  unfold packQF bitsOf
  simp only [List.length_append, pairEncodeF_len, natEnc_len, List.length_cons,
    List.length_nil]
  omega

theorem packQF_len_ge (op c k x t) : 2 ≤ (packQF op c k x t).length := by
  rw [packQF_len]
  have h1 : 4 ≤ (encOProg op).length := encOProg_len_ge op
  omega

-- ════════════════════ 2. 解析出的三個參數 ════════════════════

/-- 證書長度界 = **解碼出的**顯式多項式界（與尾巴內容無關） -/
def certLen (q : List Bool) : Nat := timeB (decCOf q) (decKOf q) ((decXOf q).length)

/-- 執行步數界 = 字串總長減 2（由尾巴長度提供多項式预算） -/
def runLen (q : List Bool) : Nat := q.length - 2

theorem certLen_packQ (op c k x t) : certLen (packQ op c k x t) = timeB c k x.length := by
  unfold certLen
  rw [decCOf_pack, decKOf_pack, decXOf_pack]

theorem runLen_lt_len {q : List Bool} (hq : 2 ≤ q.length) :
      runLen q + 1 < q.length := by
  unfold runLen
  have h3 : (q.length - 2) + 1 < q.length := by omega
  exact h3

-- 尾巴長度 ⇒ 模擬步數下界（前綴至少長 18）
theorem runLen_packQ_ge (op c k x t) : t.length + 17 ≤ runLen (packQ op c k x t) := by
  unfold runLen
  rw [packQ_len]
  have h1 : 4 ≤ (encOProg op).length := encOProg_len_ge op
  omega

-- ════════════════════ 3. 良基構造的神諭 ════════════════════

/-- 查詢語義（Bool）：直接以字串解析出的 `op`、`x` 問「∃ y, |y| ≤ certLen q,
   在 `runLen q` 步內 op 於 (x,y) 接受」。 -/
noncomputable def answerQB (q : List Bool) (O : Oracle) : Bool :=
  if (∃ (y : List Bool), y.length ≤ certLen q ∧
        ((runO (decOpOf q) O (runLen q) (initConfig (decXOf q) y)).q == 1))
    then true else false

theorem answerQB_pos {q : List Bool} {O : Oracle}
      (h : ∃ (y : List Bool), y.length ≤ certLen q ∧
            ((runO (decOpOf q) O (runLen q) (initConfig (decXOf q) y)).q == 1)) :
      answerQB q O = true := by
  unfold answerQB
  rw [if_pos h]

theorem answerQB_neg {q : List Bool} {O : Oracle}
      (h : ¬(∃ (y : List Bool), y.length ≤ certLen q ∧
            ((runO (decOpOf q) O (runLen q) (initConfig (decXOf q) y)).q == 1))) :
      answerQB q O = false := by
  unfold answerQB
  rw [if_neg h]

theorem answerQB_iff (q : List Bool) (O : Oracle) :
      answerQB q O = true ↔
        ∃ (y : List Bool), y.length ≤ certLen q ∧
          ((runO (decOpOf q) O (runLen q) (initConfig (decXOf q) y)).q == 1) := by
  constructor
  · intro h
    by_cases hP : (∃ (y : List Bool), y.length ≤ certLen q ∧
          ((runO (decOpOf q) O (runLen q) (initConfig (decXOf q) y)).q == 1))
    · exact hP
    · rw [answerQB_neg hP] at h
      exact absurd h (by simp)
  · intro h
    exact answerQB_pos h

noncomputable def ASeq : Nat → Oracle
  | 0 => fun _ => false
  | n + 1 => fun q => if q.length = n then answerQB q (ASeq n) else ASeq n q

/-- 最終神諭：取自己長度的下一階近似（Kleene 遞歸點視角） -/
noncomputable def collapseA : Oracle := fun q => ASeq (q.length + 1) q

theorem ASeq_succ_eq {q : List Bool} {n : Nat} (h : q.length = n) :
      ASeq (n + 1) q = answerQB q (ASeq n) := by
  show (if q.length = n then answerQB q (ASeq n) else ASeq n q) = _
  rw [if_pos h]

theorem ASeq_succ_ne {q : List Bool} {n : Nat} (h : ¬(q.length = n)) :
      ASeq (n + 1) q = ASeq n q := by
  show (if q.length = n then answerQB q (ASeq n) else ASeq n q) = _
  rw [if_neg h]

/-- 單調性：`length q < m → m ≤ n → ASeq m q = ASeq n q` -/
theorem ASeq_mono {q : List Bool} {m : Nat} (hm : q.length < m) :
      ∀ n : Nat, m ≤ n → ASeq m q = ASeq n q := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · have hc : ¬(q.length = n) := by omega
        show ASeq m q = ASeq (n + 1) q
        rw [ASeq_succ_ne hc]
        exact ih (Nat.le_of_lt_succ hlt)
      · rfl

-- ════════════════════ 4. Agreement：神諭同義 ⇒ 執行相同 ════════════════════

theorem stepO_cong_of {op : OracleProgram} {O O' : Oracle} {c : Config}
      (h : O (wStr c.w) = O' (wStr c.w)) : stepO op O c = stepO op O' c := by
  unfold stepO
  by_cases hbq : (c.q == op.qQ)
  · rw [if_pos hbq, if_pos hbq]
    rw [h]
  · rw [if_neg hbq, if_neg hbq]

theorem runO_cong_of_mid {op : OracleProgram} {O O' : Oracle} {c : Config} :
      ∀ (n : Nat), (∀ m < n,
          O (wStr (runO op O m c).w) = O' (wStr (runO op O m c).w)) →
        runO op O n c = runO op O' n c
  | 0, _ => rfl
  | n + 1, h => by
      have h' : ∀ m < n,
          O (wStr (runO op O m c).w) = O' (wStr (runO op O m c).w) :=
        fun m hm => h m (Nat.lt_succ_of_lt hm)
      have hIH : runO op O n c = runO op O' n c := runO_cong_of_mid n h'
      have hq : O (wStr (runO op O' n c).w) = O' (wStr (runO op O' n c).w) := by
        rw [← hIH]
        exact h n (Nat.lt_succ_self n)
      show stepO op O (runO op O n c) = stepO op O' (runO op O' n c)
      rw [hIH]
      exact stepO_cong_of hq

/-- 只需長度界（用 `queryLen_bound_init`） -/
theorem runO_cong_of_len {op : OracleProgram} {O O' : Oracle} {x y : List Bool} (n : Nat)
      (h : ∀ q' : List Bool, q'.length ≤ n + 1 → O q' = O' q') :
      ∀ m ≤ n, runO op O m (initConfig x y) = runO op O' m (initConfig x y) := by
  intro m hm
  refine runO_cong_of_mid m ?_
  intro j hj
  apply h
  have hb := @queryLen_bound_init op O x y j
  omega

-- ════════════════════ 5. 真值定理 ════════════════════

theorem ASeq_len_eq_collapseA {q w : List Bool} (hw : w.length < q.length) :
      ASeq q.length w = collapseA w := by
  have h1 : ASeq (w.length + 1) w = ASeq q.length w :=
    ASeq_mono (m := w.length + 1) (Nat.lt_succ_self w.length) q.length (by omega)
  rw [← h1]
  rfl

theorem runO_cong_trunc {q : List Bool} (hq : 2 ≤ q.length) (op x y) :
      runO op (fun u => ASeq q.length u) (runLen q) (initConfig x y) =
        runO op collapseA (runLen q) (initConfig x y) := by
  refine runO_cong_of_len (op := op) (O' := collapseA) (n := runLen q) ?_ (runLen q)
      (Nat.le_refl _)
  intro w hw
  exact ASeq_len_eq_collapseA (Nat.lt_of_le_of_lt hw (by
    have hh := @runLen_lt_len q hq
    omega))

/-- `collapseA` 在長度 ≥ 2 的字串上等於「以自身為準的搜索值」 -/
theorem collapseA_fix {q : List Bool} (hq : 2 ≤ q.length) :
      answerQB q (fun u => ASeq q.length u) = answerQB q collapseA := by
    have hconv : (∃ (y : List Bool), y.length ≤ certLen q ∧
            ((runO (decOpOf q) (fun u => ASeq q.length u) (runLen q)
                (initConfig (decXOf q) y)).q == 1))
        ↔ (∃ (y : List Bool), y.length ≤ certLen q ∧
            ((runO (decOpOf q) collapseA (runLen q) (initConfig (decXOf q) y)).q == 1)) :=
      ⟨fun ⟨y, hy, hacc⟩ => ⟨y, hy, by
          rw [← runO_cong_trunc hq (decOpOf q) (decXOf q) y]; exact hacc⟩,
        fun ⟨y, hy, hacc⟩ => ⟨y, hy, by
          rw [runO_cong_trunc hq (decOpOf q) (decXOf q) y]; exact hacc⟩⟩
    by_cases hEX : (∃ (y : List Bool), y.length ≤ certLen q ∧
            ((runO (decOpOf q) (fun u => ASeq q.length u) (runLen q)
                (initConfig (decXOf q) y)).q == 1))
    · rw [answerQB_pos hEX, answerQB_pos (hconv.1 hEX)]
    · rw [answerQB_neg hEX, answerQB_neg (mt hconv.2 hEX)]

/-- 神謖值的展開 -/
theorem collapseA_val {q : List Bool} (hq : 2 ≤ q.length) :
      collapseA q = answerQB q collapseA := by
  unfold collapseA
  rw [ASeq_succ_eq (Eq.refl _), collapseA_fix hq]
  rfl

/-- 正向：NP 搜索 ⇒ 神謖答 true -/
theorem collapseA_pack_iff (op c k x t) :
      (collapseA (packQ op c k x t) = true) ↔
        ∃ y, y.length ≤ certLen (packQ op c k x t) ∧
          ((runO op collapseA (runLen (packQ op c k x t)) (initConfig x y)).q == 1) := by
    rw [collapseA_val (packQ_len_ge op c k x t), answerQB_iff,
        decOpOf_pack op c k x t, decXOf_pack op c k x t]

theorem collapseA_packT (op c k x t) :
      (collapseA (packQ op c k x t) = true) ↔
        ∃ y, y.length ≤ timeB c k x.length ∧
          ((runO op collapseA (runLen (packQ op c k x t)) (initConfig x y)).q == 1) := by
  rw [collapseA_pack_iff, certLen_packQ]

/-- 逆向（同輸入 x）：神謖答 true ⇒ 存在接受 run，且證書界即 fill -/
theorem collapseA_pack_exists (op c k x t) (hqT : collapseA (packQ op c k x t) = true) :
      ∃ y, y.length ≤ timeB c k x.length ∧
        ((runO op collapseA (runLen (packQ op c k x t)) (initConfig x y)).q == 1) :=
  (collapseA_packT op c k x t).mp hqT

/-- 正向（同輸入 x）：接受 run ⇒ 神謖答 true -/
theorem collapseA_pack_true (op c k x t) (y : List Bool) (hy : y.length ≤ timeB c k x.length)
      (hacc : ((runO op collapseA (runLen (packQ op c k x t)) (initConfig x y)).q == 1)) :
      collapseA (packQ op c k x t) = true :=
  (collapseA_packT op c k x t).mpr ⟨y, hy, hacc⟩

theorem certLen_packQF (op c k x t) : certLen (packQF op c k x t) = timeB c k x.length := by
  unfold certLen
  rw [decCOf_packQF, decKOf_packQF, decXOf_packQF]

theorem runLen_packQF_ge (op c k x t) : t.length + 17 ≤ runLen (packQF op c k x t) := by
  unfold runLen
  rw [packQF_len]
  have h1 : 4 ≤ (encOProg op).length := encOProg_len_ge op
  omega

theorem collapseA_packQF_iff (op c k x t) :
      (collapseA (packQF op c k x t) = true) ↔
        ∃ y, y.length ≤ timeB c k x.length ∧
          ((runO op collapseA (runLen (packQF op c k x t)) (initConfig x y)).q == 1) := by
  rw [collapseA_val (packQF_len_ge op c k x t), answerQB_iff,
      decOpOf_packQF op c k x t, decXOf_packQF op c k x t, certLen_packQF]

-- 逆向：神謖答 true ⇒ 存在接受 run

-- （旧版 `collapseA_exists` 已由 `collapseA_pack_exists` 取代）

-- ════════════════════ 6. BGS 左半：SearchReduce 條件化 ════════════════════

/-- 「把 NP 搜索還原成一次神諭查詢」的確定性機器族（接收 `InNP_rel` 的停機條件與語義刻畫）。 -/
def SearchReduce : Prop :=
  ∀ (L : Language) (op : OracleProgram) (c k : Nat),
    (∀ x y, HaltedO op collapseA (runO op collapseA (timeB c k (x.length + y.length)) (initConfig x y))) →
    (∀ x, L x = true ↔
        ∃ y, y.length ≤ timeB c k x.length ∧
          ((runO op collapseA (timeB c k (x.length + y.length)) (initConfig x y)).q == 1)) →
      InP_rel collapseA L

/-- 由 `SearchReduce` 得 BGS 左半 `BGS_collapsing`（witness = `collapseA`） -/
theorem bgs_collapsing_of_searchReduce (h : SearchReduce) : BGS_collapsing := by
  refine ⟨collapseA, ?_⟩
  intro L hNP
  obtain ⟨op, c, k, hhalt, hchar⟩ := hNP
  exact h L op c k hhalt hchar

/-- 完整 BGS 雙向定理：左半由 `SearchReduce`，右半由已驗證的
   `OracleDiag.BGS_separation`。 -/
theorem bgs_full_of_searchReduce (h : SearchReduce) : BGS_Theorem oracleWorld :=
  And.intro (bgs_collapsing_of_searchReduce h) BGS_separation

-- ════════════════════ 8. detOp：把 NP 驗證機模擬成一次神諭查詢 ════════════════════

-- ────────────── 8.1 配置正規形、過渡簡寫與套用/匹配引理 ──────────────

/-- 配置正規形：`wl` = 當前格**左側**（Core 反序存放）、`c0` = 當前格、`wr` = 右側。
    工作帶內容（正序）= `wl.reverse ++ [c0] ++ wr`。 -/
def wcfg (st : Nat) (xt yt : Tape) (wl : List Sym) (c0 : Sym) (wr : List Sym) : Config :=
  { x := xt, y := yt, w := ⟨wl, c0, wr⟩, q := st }

/-- 轉換簡寫：只測工作帶（`a`/`b` 取 `none` = 不測試）、兩條唯讀帶不動。 -/
def mT (q q' : Nat) (d : Option Sym) (mv : Move) (wd : Option Sym) : Trans :=
  { q := q, a := none, b := none, d := d, q' := q', mx := false, my := false, mw := mv, wd := wd }

-- 套用轉換：直接 `rfl`（正規形下結構完全對齐）
theorem applyT_wR {q q' : Nat} {d : Option Sym} {b c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      applyTrans (mT q q' d Move.R (Option.some b)) (wcfg q xt yt wl c0 wr)
        = wcfg q' xt yt (b :: wl) (hd wr) wr.tail := rfl
theorem applyT_R {q q' : Nat} {d : Option Sym} {c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      applyTrans (mT q q' d Move.R none) (wcfg q xt yt wl c0 wr)
        = wcfg q' xt yt (c0 :: wl) (hd wr) wr.tail := rfl
theorem applyT_L {q q' : Nat} {d : Option Sym} {c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      applyTrans (mT q q' d Move.L none) (wcfg q xt yt wl c0 wr)
        = wcfg q' xt yt wl.tail (hd wl) (c0 :: wr) := rfl
theorem applyT_Lw {q q' : Nat} {d : Option Sym} {b : Sym} {c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      applyTrans (mT q q' d Move.L (Option.some b)) (wcfg q xt yt wl c0 wr)
        = wcfg q' xt yt wl.tail (hd wl) (b :: wr) := rfl
theorem applyT_N {q q' : Nat} {d : Option Sym} {c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      applyTrans (mT q q' d Move.N none) (wcfg q xt yt wl c0 wr)
        = wcfg q' xt yt wl c0 wr := rfl
theorem applyT_Nw {q q' : Nat} {d : Option Sym} {b : Sym} {c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      applyTrans (mT q q' d Move.N (Option.some b)) (wcfg q xt yt wl c0 wr)
        = wcfg q' xt yt wl b wr := rfl

/-- 匹配事實：具體符號測試與「萬能」測試（`d := none`） -/
theorem enT_true {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' (some (some true)) mv wd) (wcfg q xt yt wl (some true) wr) = true := by
  simp [mT, wcfg, enabled, optMatch]
theorem enT_false {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' (some (some false)) mv wd) (wcfg q xt yt wl (some false) wr) = true := by
  simp [mT, wcfg, enabled, optMatch]
theorem enT_true_no {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' (some (some true)) mv wd) (wcfg q xt yt wl (some false) wr) = false := by
  simp [mT, wcfg, enabled, optMatch]
theorem enT_true_nil {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' (some (some true)) mv wd) (wcfg q xt yt wl none wr) = false := by
  simp [mT, wcfg, enabled, optMatch]
theorem enT_false_no {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' (some (some false)) mv wd) (wcfg q xt yt wl (some true) wr) = false := by
  simp [mT, wcfg, enabled, optMatch]
theorem enT_false_nil {q q' : Nat} {mv : Move} {wd : Option Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' (some (some false)) mv wd) (wcfg q xt yt wl none wr) = false := by
  simp [mT, wcfg, enabled, optMatch]
theorem enT_any {q q' : Nat} {mv : Move} {wd : Option Sym} {c0 : Sym} {xt yt : Tape} (wl wr : List Sym) :
      enabled (mT q q' none mv wd) (wcfg q xt yt wl c0 wr) = true := by
  simp [mT, wcfg, enabled, optMatch]

/-- 狀態不匹配 ⇒ 該轉換不 enabled（所有跨階段分派都靠它） -/
theorem natBeq_false {a b : Nat} (h : ¬ (a = b)) : (a == b) = false := by simp [h]
theorem enabled_false_q {tr : Trans} {c : Config} (h : ¬ (c.q = tr.q)) : enabled tr c = false := by
  unfold enabled
  rw [natBeq_false (a := tr.q) (b := c.q) (fun hh => h hh.symm)]
  simp

/-- 清單中的格全非空白（走位引理的條件） -/
def nbL (l : List Sym) : Prop := ∀ x ∈ l, x ≠ none
theorem nbL_nil : nbL ([] : List Sym) := by simp [nbL]
theorem nbL_cons {s : Sym} (hs : s ≠ none) (l : List Sym) (h : nbL l) : nbL (s :: l) := by
  intro a hms
  simp only [List.mem_cons] at hms
  cases hms with
  | inl heq => subst heq; exact hs
  | inr hms' => exact h a hms'
theorem nbL_map (u : List Bool) : nbL (List.map some u) := by
  induction u with
  | nil => exact nbL_nil
  | cons b r ih => exact nbL_cons (by simp) _ ih

-- ────────────── 8.2 主分派引理 `fm_at` 與鏈式寫入（結構歸納） ──────────────

/-- **主分派引理**：程式中唯一處於當前狀態的轉換若匹配 ⇒ `firstMatch` 命中它。 -/
theorem fm_at {prog : Program} {tr : Trans} {c : Config}
    (hmem : tr ∈ prog)
    (hun : ∀ t ∈ prog, t.q = c.q → t = tr)
    (hmt : enabled tr c = true) :
      firstMatch prog c = some tr := by
  induction prog with
  | nil => exact absurd hmem (by simp)
  | cons t p ih =>
      by_cases hce : t = tr
      · subst hce
        rw [firstMatch_pos _ _ _ hmt]
      · have hnin : ¬ (c.q = t.q) := fun hh => hce (hun t List.mem_cons_self hh.symm)
        have hmem' : tr ∈ p := by
          rw [List.mem_cons] at hmem
          exact hmem.resolve_left (fun h => hce h.symm)
        rw [firstMatch_neg _ _ _ (enabled_false_q hnin)]
        exact ih hmem' (fun t' ht' hh => hun t' (List.mem_cons_of_mem t ht') hh)

/-- 單步寫入：在任何帶格寫 `b` 然後右移 -/
def wT (s s' : Nat) (b : Sym) : Trans := mT s s' none Move.R (Option.some b)

theorem wT_en (s s' : Nat) (b : Sym) (xt yt : Tape) (W : List Sym) (c0 : Sym) (wr : List Sym) :
      enabled (wT s s' b) (wcfg s xt yt W c0 wr) = true := by
    show enabled (mT s s' none Move.R (Option.some b)) (wcfg s xt yt W c0 wr) = true
    exact enT_any _ _

/-- 依序寫出一串符號（只使用空白帶尾）。起始態 `s`、終態 `s + |L|`。 -/
def wseqProg : List Sym → Nat → Program
  | [], _ => []
  | (b :: r), s => wT s (s+1) b :: wseqProg r (s+1)

theorem run_wseq : ∀ (L : List Sym) (s : Nat) (P : Program) (xt yt : Tape) (W : List Sym),
      (∀ (L₁ L₂ : List Sym) (b : Sym) (W' : List Sym) (c0 : Sym) (wr : List Sym) (σ : Nat),
            L = L₁ ++ (b :: L₂) → s + L₁.length = σ →
            firstMatch P (wcfg σ xt yt W' c0 wr) = some (wT σ (σ+1) b)) →
      run P L.length (wcfg s xt yt W none []) = wcfg (s + L.length) xt yt (L.reverse ++ W) none [] := by
  intro L
  induction L with
  | nil =>
      intro s P xt yt W hfm
      show run P 0 (wcfg s xt yt W none []) = wcfg s xt yt ([] ++ W) none []
      rw [run]
      show wcfg s xt yt ([] ++ W) none [] = wcfg s xt yt W none []
      rfl
  | cons a t ih =>
      intro s P xt yt W hfm
      have hstep : step P (wcfg s xt yt W none []) = wcfg (s+1) xt yt (a :: W) none [] := by
        have h₀ : firstMatch P (wcfg s xt yt W none []) = some (wT s (s+1) a) :=
          hfm [] t a W none [] s rfl rfl
        rw [step, h₀]
        show applyTrans (mT s (s+1) none Move.R (Option.some a)) (wcfg s xt yt W none [])
            = wcfg (s+1) xt yt (a :: W) none []
        rw [applyT_wR]
        simp only [hd, List.tail]
      have hfm2 : ∀ (L₁ L₂ : List Sym) (b : Sym) (W' : List Sym) (c0 : Sym) (wr : List Sym) (σ : Nat),
            t = L₁ ++ (b :: L₂) → s + 1 + L₁.length = σ →
            firstMatch P (wcfg σ xt yt W' c0 wr) = some (wT σ (σ+1) b) := by
        intro L₁ L₂ b W' c0 wr σ ht hs
        have hL : (a :: t) = (a :: L₁) ++ (b :: L₂) :=
          (congrArg (fun u => a :: u) ht).trans rfl
        have hlen : s + (a :: L₁).length = σ := by rw [List.length_cons]; omega
        exact hfm (a :: L₁) L₂ b W' c0 wr σ hL hlen
      have hsh : run P (t.length + 1) (wcfg s xt yt W none [])
            = run P t.length (step P (wcfg s xt yt W none [])) := by
        rw [Nat.add_comm, run_add]
        exact congrArg (run P t.length) (show run P 1 (wcfg s xt yt W none []) = _ from rfl)
      have hEq : (s + 1 + t.length) = s + (t.length + 1) := by omega
      rw [List.length_cons, List.reverse_cons, hsh, hstep, ih (s+1) P xt yt (a :: W) hfm2, hEq]
      simp only [List.append_assoc]
      rfl

-- ═════════════════ 8.3 基礎設施：右側全空白、重複符號、RunsIn 組合子 ═════════════════

/-- 通用過渡縮寫：`a`/`b` 測兩條唯讀帶當前格，`d` 測工作帶；`mx`/`my` 控制唯讀帶右移 -/
def tG (q q' : Nat) (a b d : Option Sym) (mx my : Bool) (mv : Move) (wd : Option Sym) : Trans :=
  { q := q, a := a, b := b, d := d, q' := q', mx := mx, my := my, mw := mv, wd := wd }

@[simp] theorem mT_q (q q' : Nat) (d : Option Sym) (mv : Move) (wd : Option Sym) :
    (mT q q' d mv wd).q = q := rfl
@[simp] theorem tG_q (q q' : Nat) (a b d : Option Sym) (mx my : Bool) (mv : Move)
    (wd : Option Sym) : (tG q q' a b d mx my mv wd).q = q := rfl

theorem nbL_append {a b : List Sym} (ha : nbL a) (hb : nbL b) : nbL (a ++ b) := by
  intro s hs
  rw [List.mem_append] at hs
  cases hs with
  | inl h1 => exact ha s h1
  | inr h2 => exact hb s h2

theorem nbL_singleton {s : Sym} (hs : s ≠ none) : nbL [s] :=
  nbL_cons hs [] nbL_nil

theorem nbL_reverse {l : List Sym} (hl : nbL l) : nbL l.reverse := by
  intro s hs
  rw [List.mem_reverse] at hs
  exact hl s hs

theorem nbL_tail {a : Sym} {A : List Sym} (h : nbL (a :: A)) : nbL A := by
  intro x hx
  exact h x (List.mem_cons_of_mem a hx)

/-- 右側工作帶全空白不變量（統一消除 `[none]` vs `[]` 的列表雜訊） -/
def blL (l : List Sym) : Prop := ∀ s ∈ l, s = none

theorem blL_nil : blL ([] : List Sym) := by
  intro s hs; cases hs

theorem blL_cons {s : Sym} (hs : s = none) {l : List Sym} (hl : blL l) : blL (s :: l) := by
  intro x hx
  simp only [List.mem_cons] at hx
  cases hx with
  | inl heq => subst heq; exact hs
  | inr hmem => exact hl x hmem

theorem blL_tail {l : List Sym} (hl : blL l) : blL l.tail := by
  cases l with
  | nil => exact blL_nil
  | cons a r =>
      intro x hx
      exact hl x (List.mem_cons_of_mem a hx)

theorem blL_hd {l : List Sym} (hl : blL l) : hd l = none := by
  cases l with
  | nil => rfl
  | cons a r => exact hl a (List.mem_cons_self ..)

theorem blL_append {l1 l2 : List Sym} (h1 : blL l1) (h2 : blL l2) : blL (l1 ++ l2) := by
  intro s hs
  rw [List.mem_append] at hs
  cases hs with
  | inl ha => exact h1 s ha
  | inr hb => exact h2 s hb

theorem hd_cons_tail {l : List Sym} (h : l ≠ []) : hd l :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons u us => rfl

/-- 重複單一符號 -/
def repS (n : Nat) (s : Sym) : List Sym := List.replicate n s

theorem repS_zero (s : Sym) : repS 0 s = [] := rfl
theorem repS_succ (n : Nat) (s : Sym) : repS (n + 1) s = s :: repS n s := rfl
theorem repS_length (n : Nat) (s : Sym) : (repS n s).length = n := List.length_replicate ..

theorem repS_append_single (n : Nat) (s : Sym) : repS n s ++ [s] = s :: repS n s := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show s :: (repS k s ++ [s]) = s :: s :: repS k s
      rw [ih]

theorem repS_add (a b : Nat) (s : Sym) : repS (a + b) s = repS a s ++ repS b s := by
  induction a with
  | zero => simp [repS_zero]
  | succ k ih =>
      rw [Nat.succ_add, repS_succ, repS_succ, List.cons_append, ih]

theorem nbL_repS {n : Nat} {s : Sym} (hs : s ≠ none) : nbL (repS n s) := by
  induction n with
  | zero => exact nbL_nil
  | succ k ih => exact nbL_cons hs _ ih

theorem nbL_pairEncodeF : ∀ (l : List Bool), nbL (List.map some (pairEncodeF l))
  | [] => nbL_nil
  | (b :: r) => by
      simp only [pairEncodeF, pairOfF, List.map_append, List.map_cons, List.map_nil]
      refine nbL_append ?_ (nbL_pairEncodeF r)
      exact nbL_cons (by simp) _ (nbL_cons (by simp) _ (nbL_cons (by simp) _ nbL_nil))

theorem nbL_pairEncode : ∀ (l : List Bool), nbL (List.map some (pairEncode l))
  | [] => nbL_nil
  | (b :: r) => by
      simp only [pairEncode, pairOf, List.map_append, List.map_cons, List.map_nil]
      refine nbL_append ?_ (nbL_pairEncode r)
      exact nbL_cons (by simp) _ (nbL_cons (by simp) _ (nbL_cons (by simp) _ nbL_nil))

/-- 跳過前段：前段所有轉換的狀態都不是當前狀態 ⇒ `firstMatch (prog ++ rest) c = firstMatch rest c`。 -/
theorem fm_skip {prog : Program} : ∀ {rest : Program} {c : Config},
    (∀ t ∈ prog, ¬(c.q = t.q)) → firstMatch (prog ++ rest) c = firstMatch rest c := by
  induction prog with
  | nil => intro rest c _; rfl
  | cons t p ih =>
      intro rest c hskip
      have hnin : ¬ (c.q = t.q) := hskip t List.mem_cons_self
      have hmem : ∀ t' ∈ p, ¬ (c.q = t'.q) := fun t' ht' => hskip t' (List.mem_cons_of_mem t ht')
      rw [List.cons_append, firstMatch_neg t (p ++ rest) c (enabled_false_q hnin)]
      exact ih hmem

theorem firstMatch_append_left {p1 p2 : Program} {c : Config} {tr : Trans}
    (h : firstMatch p1 c = some tr) : firstMatch (p1 ++ p2) c = some tr := by
  induction p1 with
  | nil => simp [firstMatch] at h
  | cons t r ih =>
      rw [List.cons_append]
      cases he : enabled t c
      · rw [firstMatch_neg _ _ _ he] at h ⊢
        exact ih h
      · rw [firstMatch_pos _ _ _ he] at h ⊢
        exact h

theorem runO_add (op : OracleProgram) (O : Oracle) (m n : Nat) (c : Config) :
    runO op O (m + n) c = runO op O n (runO op O m c) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ, runO, ih, runO]

theorem runO_succ_left (op : OracleProgram) (O : Oracle) (n : Nat) (c : Config) :
    runO op O (n + 1) c = runO op O n (stepO op O c) := by
  rw [Nat.add_comm]
  exact runO_add op O 1 n c

/-- 子程式局部執行關係：每一步的狀態都嚴格落在 `[lo, hi)` 內且完全由 `sub` 驅動 -/
inductive RunsIn (sub : Program) (lo hi : Nat) : Nat → Config → Config → Prop
  | zero (c : Config) : RunsIn sub lo hi 0 c c
  | step {n : Nat} {c c₁ c₂ : Config} {tr : Trans}
      (hlo : lo ≤ c.q) (hhi : c.q < hi)
      (hfm : firstMatch sub c = some tr)
      (happly : applyTrans tr c = c₁)
      (hrest : RunsIn sub lo hi n c₁ c₂) :
      RunsIn sub lo hi (n + 1) c c₂

theorem RunsIn.trans {sub : Program} {lo hi m n : Nat} {c₁ c₂ c₃ : Config}
    (h1 : RunsIn sub lo hi m c₁ c₂) (h2 : RunsIn sub lo hi n c₂ c₃) :
    RunsIn sub lo hi (m + n) c₁ c₃ := by
  induction h1 with
  | zero => simpa using h2
  | step hlo hhi hfm happly _ ih =>
      rw [Nat.succ_add]
      exact RunsIn.step hlo hhi hfm happly (ih h2)

theorem RunsIn.trans_eq {sub : Program} {lo hi m n : Nat} {c₁ c₂ c₂' c₃ : Config}
    (h1 : RunsIn sub lo hi m c₁ c₂) (heq : c₂ = c₂') (h2 : RunsIn sub lo hi n c₂' c₃) :
    RunsIn sub lo hi (m + n) c₁ c₃ := by
  subst heq
  exact RunsIn.trans h1 h2

theorem RunsIn.cast {sub : Program} {lo hi m : Nat} {c₁ c₁' c₂ c₂' : Config}
    (h1 : c₁' = c₁) (h2 : c₂ = c₂') (h : RunsIn sub lo hi m c₁ c₂) :
    RunsIn sub lo hi m c₁' c₂' := by
  subst h1; subst h2; exact h

theorem RunsIn.weaken {sub : Program} {lo lo' hi hi' n : Nat} {c₁ c₂ : Config}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : RunsIn sub lo hi n c₁ c₂) :
    RunsIn sub lo' hi' n c₁ c₂ := by
  induction h with
  | zero c => exact RunsIn.zero c
  | step h1 h2 hfm happly _ ih =>
      exact RunsIn.step (Nat.le_trans hlo h1) (Nat.lt_of_lt_of_le h2 hhi) hfm happly ih

theorem stepO_of_sub {op : OracleProgram} {O : Oracle} {p1 sub p2 : Program}
    {lo hi : Nat} {c c₁ : Config} {tr : Trans}
    (hprog : op.prog = p1 ++ sub ++ p2)
    (hp1 : ∀ t ∈ p1, t.q < lo)
    (hqQ : hi ≤ op.qQ)
    (hlo : lo ≤ c.q) (hhi : c.q < hi)
    (hfm : firstMatch sub c = some tr)
    (happly : applyTrans tr c = c₁) :
    stepO op O c = c₁ := by
  have hneQ : (c.q == op.qQ) = false := natBeq_false (by omega)
  have hfmFull : firstMatch op.prog c = some tr := by
    rw [hprog, List.append_assoc, fm_skip]
    · exact firstMatch_append_left hfm
    · intro t ht hq
      have := hp1 t ht
      omega
  unfold stepO
  rw [if_neg (by rw [hneQ]; simp)]
  unfold step
  rw [hfmFull]
  dsimp only
  rw [happly]

/-- 子程式嵌入更大程式：只要 `full = p1 ++ sub ++ p2` 且 `p1` 狀態都小於 `lo` -/
theorem RunsIn.embed {full p1 sub p2 : Program} {lo lo' hi hi' n : Nat} {c₁ c₂ : Config}
    (hfull : full = p1 ++ sub ++ p2)
    (hp1 : ∀ t ∈ p1, t.q < lo)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (h : RunsIn sub lo hi n c₁ c₂) :
    RunsIn full lo' hi' n c₁ c₂ := by
  induction h with
  | zero c => exact RunsIn.zero c
  | step h1 h2 hfm happly _ ih =>
      refine RunsIn.step (Nat.le_trans hlo h1) (Nat.lt_of_lt_of_le h2 hhi) ?_ happly ih
      rw [hfull, List.append_assoc, fm_skip]
      · exact firstMatch_append_left hfm
      · intro t ht hq
        have := hp1 t ht
        omega

/-- 把局部 `RunsIn` 一鍵升格為 `OracleProgram` 的 `runO` -/
theorem RunsIn.to_runO {op : OracleProgram} {O : Oracle} {p1 sub p2 : Program}
    {lo hi n : Nat} {c₁ c₂ : Config}
    (hprog : op.prog = p1 ++ sub ++ p2)
    (hp1 : ∀ t ∈ p1, t.q < lo)
    (hqQ : hi ≤ op.qQ)
    (h : RunsIn sub lo hi n c₁ c₂) :
    runO op O n c₁ = c₂ := by
  induction h with
  | zero => rfl
  | step hlo hhi hfm happly _ ih =>
      rw [runO_succ_left, stepO_of_sub hprog hp1 hqQ hlo hhi hfm happly]
      exact ih

theorem RunsIn.single {sub : Program} {lo hi : Nat} {c c₁ : Config} {tr : Trans}
    (hlo : lo ≤ c.q) (hhi : c.q < hi)
    (hfm : firstMatch sub c = some tr)
    (happly : applyTrans tr c = c₁) :
    RunsIn sub lo hi 1 c c₁ :=
  RunsIn.step hlo hhi hfm happly (RunsIn.zero c₁)

theorem RunsIn.stepW {sub : Program} {lo hi n st : Nat} {xt yt : Tape}
    {wl : List Sym} {c0 : Sym} {wr : List Sym} {c₁ c₂ : Config} {tr : Trans}
    (hlo : lo ≤ st) (hhi : st < hi)
    (hfm : firstMatch sub (wcfg st xt yt wl c0 wr) = some tr)
    (happly : applyTrans tr (wcfg st xt yt wl c0 wr) = c₁)
    (hrest : RunsIn sub lo hi n c₁ c₂) :
    RunsIn sub lo hi (n + 1) (wcfg st xt yt wl c0 wr) c₂ :=
  RunsIn.step hlo hhi hfm happly hrest

theorem RunsIn.singleW {sub : Program} {lo hi st : Nat} {xt yt : Tape}
    {wl : List Sym} {c0 : Sym} {wr : List Sym} {c₁ : Config} {tr : Trans}
    (hlo : lo ≤ st) (hhi : st < hi)
    (hfm : firstMatch sub (wcfg st xt yt wl c0 wr) = some tr)
    (happly : applyTrans tr (wcfg st xt yt wl c0 wr) = c₁) :
    RunsIn sub lo hi 1 (wcfg st xt yt wl c0 wr) c₁ :=
  RunsIn.stepW hlo hhi hfm happly (RunsIn.zero c₁)

/-- 通用向左掃描（到指定左分隔格 `l0` 停） -/
theorem sub_scanL_eq {sub : Program} {lo hi s : Nat} (hlo : lo ≤ s) (hhi : s < hi)
    (ht : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some true) wr) =
        some (mT s s (some (some true)) Move.L none))
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some false) wr) =
        some (mT s s (some (some false)) Move.L none)) :
    ∀ (A : List Sym), nbL A → ∀ (xt yt : Tape) (wl wr : List Sym) (c0 l0 : Sym) (L : List Sym),
      c0 :: wl = A ++ l0 :: L →
      RunsIn sub lo hi A.length (wcfg s xt yt wl c0 wr) (wcfg s xt yt L l0 (A.reverse ++ wr)) := by
  intro A
  induction A with
  | nil =>
      intro _ xt yt wl wr c0 l0 L h
      simp only [List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | cons a A' ih =>
      intro hA xt yt wl wr c0 l0 L h
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hne : c0 ≠ none := hA c0 (List.mem_cons_self ..)
      have hstep : ∃ tr, firstMatch sub (wcfg s xt yt (A' ++ l0 :: L) c0 wr) = some tr ∧
          applyTrans tr (wcfg s xt yt (A' ++ l0 :: L) c0 wr) =
            wcfg s xt yt (A' ++ l0 :: L).tail (hd (A' ++ l0 :: L)) (c0 :: wr) := by
        cases c0 with
        | none => exact absurd rfl hne
        | some b =>
            cases b
            · exact ⟨mT s s (some (some false)) Move.L none, hf _ _ _ _, applyT_L _ _⟩
            · exact ⟨mT s s (some (some true)) Move.L none, ht _ _ _ _, applyT_L _ _⟩
      obtain ⟨tr, hfm, hap⟩ := hstep
      have hne_list : (A' ++ l0 :: L) ≠ [] := by simp
      have hdecomp : hd (A' ++ l0 :: L) :: (A' ++ l0 :: L).tail = A' ++ l0 :: L := by
        cases hlst : A' ++ l0 :: L with
        | nil => exact absurd hlst hne_list
        | cons u us => rfl
      have hrest := ih (nbL_tail hA) xt yt (A' ++ l0 :: L).tail (c0 :: wr) (hd (A' ++ l0 :: L)) l0 L hdecomp
      rw [List.length_cons]
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      simpa [List.reverse_cons, List.append_assoc] using hjoin

/-- 通用向左掃描（到工作帶最左端空白邊界停） -/
theorem sub_scanL_edge {sub : Program} {lo hi s : Nat} (hlo : lo ≤ s) (hhi : s < hi)
    (ht : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some true) wr) =
        some (mT s s (some (some true)) Move.L none))
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some false) wr) =
        some (mT s s (some (some false)) Move.L none)) :
    ∀ (A : List Sym), nbL A → ∀ (xt yt : Tape) (wl wr : List Sym) (c0 : Sym),
      c0 :: wl = A →
      RunsIn sub lo hi A.length (wcfg s xt yt wl c0 wr) (wcfg s xt yt [] none (A.reverse ++ wr)) := by
  intro A
  induction A with
  | nil =>
      intro _ xt yt wl wr c0 h
      simp at h
  | cons a A' ih =>
      intro hA xt yt wl wr c0 h
      simp only [List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hne : c0 ≠ none := hA c0 (List.mem_cons_self ..)
      have hstep : ∃ tr, firstMatch sub (wcfg s xt yt wl c0 wr) = some tr ∧
          applyTrans tr (wcfg s xt yt wl c0 wr) =
            wcfg s xt yt wl.tail (hd wl) (c0 :: wr) := by
        cases c0 with
        | none => exact absurd rfl hne
        | some b =>
            cases b
            · exact ⟨mT s s (some (some false)) Move.L none, hf _ _ _ _, applyT_L _ _⟩
            · exact ⟨mT s s (some (some true)) Move.L none, ht _ _ _ _, applyT_L _ _⟩
      obtain ⟨tr, hfm, hap⟩ := hstep
      cases wl with
      | nil =>
          simp only [List.tail_nil, hd, List.length_singleton, List.reverse_singleton,
            List.singleton_append] at hap ⊢
          exact RunsIn.singleW hlo hhi hfm hap
      | cons u us =>
          have hrest := ih (nbL_tail hA) xt yt us (c0 :: wr) u rfl
          rw [List.length_cons]
          have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
          simpa [List.reverse_cons, List.append_assoc] using hjoin

/-- 通用向右掃描（到指定右分隔格 `r0` 停） -/
theorem sub_scanR_eq {sub : Program} {lo hi s : Nat} (hlo : lo ≤ s) (hhi : s < hi)
    (ht : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some true) wr) =
        some (mT s s (some (some true)) Move.R none))
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some false) wr) =
        some (mT s s (some (some false)) Move.R none)) :
    ∀ (A : List Sym), nbL A → ∀ (xt yt : Tape) (wl wr : List Sym) (c0 r0 : Sym) (R : List Sym),
      c0 :: wr = A ++ r0 :: R →
      RunsIn sub lo hi A.length (wcfg s xt yt wl c0 wr) (wcfg s xt yt (A.reverse ++ wl) r0 R) := by
  intro A
  induction A with
  | nil =>
      intro _ xt yt wl wr c0 r0 R h
      simp only [List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | cons a A' ih =>
      intro hA xt yt wl wr c0 r0 R h
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hne : c0 ≠ none := hA c0 (List.mem_cons_self ..)
      have hstep : ∃ tr, firstMatch sub (wcfg s xt yt wl c0 (A' ++ r0 :: R)) = some tr ∧
          applyTrans tr (wcfg s xt yt wl c0 (A' ++ r0 :: R)) =
            wcfg s xt yt (c0 :: wl) (hd (A' ++ r0 :: R)) (A' ++ r0 :: R).tail := by
        cases c0 with
        | none => exact absurd rfl hne
        | some b =>
            cases b
            · exact ⟨mT s s (some (some false)) Move.R none, hf _ _ _ _, applyT_R _ _⟩
            · exact ⟨mT s s (some (some true)) Move.R none, ht _ _ _ _, applyT_R _ _⟩
      obtain ⟨tr, hfm, hap⟩ := hstep
      have hne_list : (A' ++ r0 :: R) ≠ [] := by simp
      have hdecomp : hd (A' ++ r0 :: R) :: (A' ++ r0 :: R).tail = A' ++ r0 :: R := by
        cases hlst : A' ++ r0 :: R with
        | nil => exact absurd hlst hne_list
        | cons u us => rfl
      have hrest := ih (nbL_tail hA) xt yt (c0 :: wl) (A' ++ r0 :: R).tail (hd (A' ++ r0 :: R)) r0 R hdecomp
      rw [List.length_cons]
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      simpa [List.reverse_cons, List.append_assoc] using hjoin

/-- 通用向右掃描（到帶尾全空白 `blL` 停） -/
theorem sub_scanR_blL {sub : Program} {lo hi s : Nat} (hlo : lo ≤ s) (hhi : s < hi)
    (ht : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some true) wr) =
        some (mT s s (some (some true)) Move.R none))
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some false) wr) =
        some (mT s s (some (some false)) Move.R none)) :
    ∀ (A : List Sym), nbL A → ∀ (xt yt : Tape) (wl wr wr0 : List Sym) (c0 : Sym),
      blL wr0 → c0 :: wr = A ++ wr0 →
      ∃ wr', blL wr' ∧
        RunsIn sub lo hi A.length (wcfg s xt yt wl c0 wr) (wcfg s xt yt (A.reverse ++ wl) none wr') := by
  intro A
  induction A with
  | nil =>
      intro _ xt yt wl wr wr0 c0 hwr0 h
      rw [List.nil_append] at h
      have hc0 : c0 = none := hwr0 c0 (by rw [← h]; exact List.mem_cons_self ..)
      have hwr : blL wr := by
        intro u hu
        exact hwr0 u (by rw [← h]; exact List.mem_cons_of_mem c0 hu)
      subst hc0
      exact ⟨wr, hwr, by simpa using RunsIn.zero (wcfg s xt yt wl none wr)⟩
  | cons a A' ih =>
      intro hA xt yt wl wr wr0 c0 hwr0 h
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hne : c0 ≠ none := hA c0 (List.mem_cons_self ..)
      have hstep : ∃ tr, firstMatch sub (wcfg s xt yt wl c0 (A' ++ wr0)) = some tr ∧
          applyTrans tr (wcfg s xt yt wl c0 (A' ++ wr0)) =
            wcfg s xt yt (c0 :: wl) (hd (A' ++ wr0)) (A' ++ wr0).tail := by
        cases c0 with
        | none => exact absurd rfl hne
        | some b =>
            cases b
            · exact ⟨mT s s (some (some false)) Move.R none, hf _ _ _ _, applyT_R _ _⟩
            · exact ⟨mT s s (some (some true)) Move.R none, ht _ _ _ _, applyT_R _ _⟩
      obtain ⟨tr, hfm, hap⟩ := hstep
      have hnext : ∃ wr1, blL wr1 ∧ hd (A' ++ wr0) :: (A' ++ wr0).tail = A' ++ wr1 := by
        cases hlst : A' ++ wr0 with
        | nil =>
            have hA' : A' = [] := (List.append_eq_nil_iff.mp hlst).1
            rw [hA']
            exact ⟨[none], blL_cons rfl blL_nil, rfl⟩
        | cons u us =>
            exact ⟨wr0, hwr0, hlst.symm⟩
      obtain ⟨wr1, hwr1, hdecomp⟩ := hnext
      obtain ⟨wr', hwr', hrest⟩ := ih (nbL_tail hA) xt yt (c0 :: wl) (A' ++ wr0).tail wr1 (hd (A' ++ wr0)) hwr1 hdecomp
      refine ⟨wr', hwr', ?_⟩
      rw [List.length_cons]
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      simpa [List.reverse_cons, List.append_assoc] using hjoin

theorem takeBits_map_append_blL {l : List Bool} {wr : List Sym} (hwr : blL wr) :
    takeBits (List.map some l ++ wr) = l := by
  induction l with
  | nil =>
      cases wr with
      | nil => rfl
      | cons s r =>
          have hs : s = none := hwr s (List.mem_cons_self ..)
          subst hs; rfl
  | cons b r ih =>
      show b :: takeBits (List.map some r ++ wr) = b :: r
      rw [ih]

-- ═════════════════ 8.4 階段 1 & 2：起跳、固定前綴與拷貝輸入 x ═════════════════

def preLen (op : OracleProgram) (c k : Nat) : Nat :=
  3 * ((encOProg op).length + (c + 1) + (k + 1))

def preSym (op : OracleProgram) (c k : Nat) : List Sym :=
  List.map some (pairEncode (encOProg op ++ natEnc c ++ natEnc k))

theorem preSym_len (op : OracleProgram) (c k : Nat) :
    (preSym op c k).length = preLen op c k := by
  simp only [preSym, List.length_map, pairEncode_len, List.length_append, natEnc_len,
    preLen, Nat.mul_add]

theorem nbL_preSym (op : OracleProgram) (c k : Nat) : nbL (preSym op c k) :=
  nbL_pairEncode _

def bootProg : Program := [tG 0 5 none none none false false Move.N none]

theorem bootProg_lt {k : Nat} (hk : 0 < k) : ∀ t ∈ bootProg, t.q < k := by
  intro t ht
  simp only [bootProg, List.mem_singleton] at ht
  subst ht; exact hk

theorem bootProg_run (x y : List Bool) :
    RunsIn bootProg 0 5 1 (initConfig x y) (wcfg 5 (ofStr x) (ofStr y) [] none []) := by
  refine RunsIn.single (tr := tG 0 5 none none none false false Move.N none)
    (by simp [initConfig]) (by simp [initConfig]) ?_ ?_
  · simp [bootProg, firstMatch, enabled, optMatch, tG, initConfig, ofStr]
  · rfl

theorem wseqProg_q_range : ∀ (L : List Sym) (s : Nat) (t : Trans),
    t ∈ wseqProg L s → s ≤ t.q ∧ t.q < s + L.length
  | [], _, _, h => by simp [wseqProg] at h
  | b :: r, s, t, h => by
      simp only [wseqProg, List.mem_cons] at h
      cases h with
      | inl heq =>
          subst heq
          simp only [wT, mT_q, List.length_cons]
          omega
      | inr hmem =>
          have ih := wseqProg_q_range r (s + 1) t hmem
          simp only [List.length_cons]
          omega

theorem run_wseq_in : ∀ (L : List Sym) (s : Nat) (xt yt : Tape) (W wr : List Sym),
    blL wr →
    ∃ wr', blL wr' ∧
      RunsIn (wseqProg L s) s (s + L.length) L.length
        (wcfg s xt yt W none wr)
        (wcfg (s + L.length) xt yt (L.reverse ++ W) none wr') := by
  intro L
  induction L with
  | nil =>
      intro s xt yt W wr hwr
      exact ⟨wr, hwr, by simpa using RunsIn.zero (wcfg s xt yt W none wr)⟩
  | cons a r ih =>
      intro s xt yt W wr hwr
      have hhd : hd wr = none := blL_hd hwr
      have hstep : applyTrans (wT s (s + 1) a) (wcfg s xt yt W none wr) =
          wcfg (s + 1) xt yt (a :: W) none wr.tail := by
        rw [wT, applyT_wR, hhd]
      have hfm : firstMatch (wseqProg (a :: r) s) (wcfg s xt yt W none wr) =
          some (wT s (s + 1) a) := by
        rw [wseqProg, firstMatch_pos _ _ _ (wT_en s (s + 1) a xt yt W none wr)]
      obtain ⟨wr', hwr', hrest⟩ := ih (s + 1) xt yt (a :: W) wr.tail (blL_tail hwr)
      refine ⟨wr', hwr', ?_⟩
      have hsub : RunsIn (wseqProg (a :: r) s) s (s + (a :: r).length) r.length
          (wcfg (s + 1) xt yt (a :: W) none wr.tail)
          (wcfg (s + 1 + r.length) xt yt (r.reverse ++ (a :: W)) none wr') := by
        refine RunsIn.embed (p1 := [wT s (s + 1) a]) (sub := wseqProg r (s + 1)) (p2 := []) ?_ ?_ (by omega) ?_ hrest
        · simp [wseqProg]
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp [wT]
        · simp only [List.length_cons]; omega
      have hjoin := RunsIn.stepW (by omega) (by simp only [List.length_cons]; omega) hfm hstep hsub
      have heq1 : s + 1 + r.length = s + (a :: r).length := by simp only [List.length_cons]; omega
      have heq2 : r.reverse ++ (a :: W) = (a :: r).reverse ++ W := by
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [heq1, heq2] at hjoin
      exact hjoin

def sCopy (op : OracleProgram) (c k : Nat) : Nat := 5 + preLen op c k

@[simp] theorem wcfg_q (st : Nat) (xt yt : Tape) (wl : List Sym) (c0 : Sym) (wr : List Sym) :
    (wcfg st xt yt wl c0 wr).q = st := rfl

theorem fm_step_ne {tr : Trans} {rest : Program} {c : Config} (h : tr.q ≠ c.q) :
    firstMatch (tr :: rest) c = firstMatch rest c :=
  firstMatch_neg tr rest c (enabled_false_q (fun hh => h hh.symm))

macro "skip_ne" : tactic =>
  `(tactic| repeat (rw [fm_step_ne]; rotate_left; { simp only [tG_q, mT_q, wcfg_q]; omega }))

/-- 階段 2：拷貝唯讀輸入 `x` 成 `pairEncode x` 並加上終止符 `some false` -/
def copyXProg (b : Nat) : Program :=
  [ tG b (b + 1) (some (some true)) none none false false Move.R (some (some true)),
    tG b (b + 3) (some (some false)) none none false false Move.R (some (some true)),
    tG b (b + 5) (some none) none none false false Move.R (some (some false)),
    tG (b + 1) (b + 2) none none none false false Move.R (some (some true)),
    tG (b + 2) b none none none true false Move.R (some (some true)),
    tG (b + 3) (b + 4) none none none false false Move.R (some (some false)),
    tG (b + 4) b none none none true false Move.R (some (some true)) ]

theorem copyXProg_q_range (b : Nat) : ∀ t ∈ copyXProg b, b ≤ t.q ∧ t.q < b + 5 := by
  intro t ht
  simp only [copyXProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

def xTape (xl : List Sym) (xs : List Bool) : Tape :=
  { left := xl, cur := hd (xs.map some), right := (xs.map some).tail }

theorem xTape_nil_ofStr (x : List Bool) : xTape [] x = ofStr x := by
  cases x with
  | nil => rfl
  | cons a r => rfl

theorem enTG_any {q q' : Nat} {mx my : Bool} {mv : Move} {wd : Option Sym}
    {xt yt : Tape} {wl wr : List Sym} {c0 : Sym} :
    enabled (tG q q' none none none mx my mv wd) (wcfg q xt yt wl c0 wr) = true := by
  simp [tG, wcfg, enabled, optMatch]

theorem copyXProg_run (b : Nat) : ∀ (xs : List Bool) (xl wl wr : List Sym) (yt : Tape),
    blL wr →
    ∃ xl' wr', blL wr' ∧
      RunsIn (copyXProg b) b (b + 5) (3 * xs.length + 1)
        (wcfg b (xTape xl xs) yt wl none wr)
        (wcfg (b + 5) (xTape xl' []) yt (some false :: ((List.map some (pairEncode xs)).reverse ++ wl)) none wr') := by
  intro xs
  induction xs with
  | nil =>
      intro xl wl wr yt hwr
      refine ⟨xl, wr.tail, blL_tail hwr, ?_⟩
      have hfm : firstMatch (copyXProg b) (wcfg b (xTape xl []) yt wl none wr) =
          some (tG b (b + 5) (some none) none none false false Move.R (some (some false))) := by
        simp [copyXProg, firstMatch, enabled, optMatch, wcfg, xTape, hd, tG]
      have happly : applyTrans (tG b (b + 5) (some none) none none false false Move.R (some (some false)))
          (wcfg b (xTape xl []) yt wl none wr) =
          wcfg (b + 5) (xTape xl []) yt (some false :: wl) none wr.tail := by
        simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, blL_hd hwr]
      simpa [pairEncode] using RunsIn.singleW (by omega) (by omega) hfm happly
  | cons a r ih =>
      intro xl wl wr yt hwr
      have hhd0 : hd wr = none := blL_hd hwr
      have hhd1 : hd wr.tail = none := blL_hd (blL_tail hwr)
      have hhd2 : hd wr.tail.tail = none := blL_hd (blL_tail (blL_tail hwr))
      have h3 : RunsIn (copyXProg b) b (b + 5) 3
          (wcfg b (xTape xl (a :: r)) yt wl none wr)
          (wcfg b (xTape (some a :: xl) r) yt (some true :: some a :: some true :: wl) none wr.tail.tail.tail) := by
        cases a with
        | true =>
            have hfm0 : firstMatch (copyXProg b) (wcfg b (xTape xl (true :: r)) yt wl none wr) =
                some (tG b (b + 1) (some (some true)) none none false false Move.R (some (some true))) := by
              simp [copyXProg, firstMatch, enabled, optMatch, wcfg, xTape, hd, tG]
            have hap0 : applyTrans (tG b (b + 1) (some (some true)) none none false false Move.R (some (some true)))
                (wcfg b (xTape xl (true :: r)) yt wl none wr) =
                wcfg (b + 1) (xTape xl (true :: r)) yt (some true :: wl) none wr.tail := by
              simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, hhd0]
            have hfm1 : firstMatch (copyXProg b) (wcfg (b + 1) (xTape xl (true :: r)) yt (some true :: wl) none wr.tail) =
                some (tG (b + 1) (b + 2) none none none false false Move.R (some (some true))) := by
              unfold copyXProg
              skip_ne
              rw [firstMatch_pos _ _ _ enTG_any]
            have hap1 : applyTrans (tG (b + 1) (b + 2) none none none false false Move.R (some (some true)))
                (wcfg (b + 1) (xTape xl (true :: r)) yt (some true :: wl) none wr.tail) =
                wcfg (b + 2) (xTape xl (true :: r)) yt (some true :: some true :: wl) none wr.tail.tail := by
              simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, hhd1]
            have hfm2 : firstMatch (copyXProg b) (wcfg (b + 2) (xTape xl (true :: r)) yt (some true :: some true :: wl) none wr.tail.tail) =
                some (tG (b + 2) b none none none true false Move.R (some (some true))) := by
              unfold copyXProg
              skip_ne
              rw [firstMatch_pos _ _ _ enTG_any]
            have hap2 : applyTrans (tG (b + 2) b none none none true false Move.R (some (some true)))
                (wcfg (b + 2) (xTape xl (true :: r)) yt (some true :: some true :: wl) none wr.tail.tail) =
                wcfg b (xTape (some true :: xl) r) yt (some true :: some true :: some true :: wl) none wr.tail.tail.tail := by
              cases r with
              | nil => simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, xTape, hd]; exact hhd2
              | cons u us => simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, xTape, hd, List.map_cons, List.tail_cons]; exact hhd2
            exact RunsIn.stepW (by omega) (by omega) hfm0 hap0
              (RunsIn.stepW (by omega) (by omega) hfm1 hap1
                (RunsIn.singleW (by omega) (by omega) hfm2 hap2))
        | false =>
            have hfm0 : firstMatch (copyXProg b) (wcfg b (xTape xl (false :: r)) yt wl none wr) =
                some (tG b (b + 3) (some (some false)) none none false false Move.R (some (some true))) := by
              simp [copyXProg, firstMatch, enabled, optMatch, wcfg, xTape, hd, tG]
            have hap0 : applyTrans (tG b (b + 3) (some (some false)) none none false false Move.R (some (some true)))
                (wcfg b (xTape xl (false :: r)) yt wl none wr) =
                wcfg (b + 3) (xTape xl (false :: r)) yt (some true :: wl) none wr.tail := by
              simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, hhd0]
            have hfm1 : firstMatch (copyXProg b) (wcfg (b + 3) (xTape xl (false :: r)) yt (some true :: wl) none wr.tail) =
                some (tG (b + 3) (b + 4) none none none false false Move.R (some (some false))) := by
              unfold copyXProg
              skip_ne
              rw [firstMatch_pos _ _ _ enTG_any]
            have hap1 : applyTrans (tG (b + 3) (b + 4) none none none false false Move.R (some (some false)))
                (wcfg (b + 3) (xTape xl (false :: r)) yt (some true :: wl) none wr.tail) =
                wcfg (b + 4) (xTape xl (false :: r)) yt (some false :: some true :: wl) none wr.tail.tail := by
              simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, hhd1]
            have hfm2 : firstMatch (copyXProg b) (wcfg (b + 4) (xTape xl (false :: r)) yt (some false :: some true :: wl) none wr.tail.tail) =
                some (tG (b + 4) b none none none true false Move.R (some (some true))) := by
              unfold copyXProg
              skip_ne
              rw [firstMatch_pos _ _ _ enTG_any]
            have hap2 : applyTrans (tG (b + 4) b none none none true false Move.R (some (some true)))
                (wcfg (b + 4) (xTape xl (false :: r)) yt (some false :: some true :: wl) none wr.tail.tail) =
                wcfg b (xTape (some false :: xl) r) yt (some true :: some false :: some true :: wl) none wr.tail.tail.tail := by
              cases r with
              | nil => simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, xTape, hd]; exact hhd2
              | cons u us => simp [tG, applyTrans, moveTape, rightMove, writeCell, wcfg, xTape, hd, List.map_cons, List.tail_cons]; exact hhd2
            exact RunsIn.stepW (by omega) (by omega) hfm0 hap0
              (RunsIn.stepW (by omega) (by omega) hfm1 hap1
                (RunsIn.singleW (by omega) (by omega) hfm2 hap2))
      obtain ⟨xl', wr', hwr', hrest⟩ := ih (some a :: xl) (some true :: some a :: some true :: wl)
        wr.tail.tail.tail yt (blL_tail (blL_tail (blL_tail hwr)))
      refine ⟨xl', wr', hwr', ?_⟩
      have hjoin := RunsIn.trans h3 hrest
      rw [show 3 + (3 * r.length + 1) = 3 * (a :: r).length + 1 by simp; omega] at hjoin
      have heq : (List.map some (pairEncode r)).reverse ++ (some true :: some a :: some true :: wl) =
          (List.map some (pairEncode (a :: r))).reverse ++ wl := by
        simp [pairEncode, pairOf, List.reverse_cons, List.append_assoc]
      rw [heq] at hjoin
      exact hjoin

-- ═════════════════ 8.5 階段 3：seedFromPairProg（三元組掃描生種子） ═════════════════

/-- 階段 3：把 `pairEncode bits` 各三元組第 3 格由 `true` 翻成 `false`，同時在右側分隔符
    `none` 之後生出 `repS bits.length (some false)`（`M = bits.length` 顆種子 `0`）。
    佔用狀態 `[b, b + 11)`，出口 `b + 11`。 -/
def seedFromPairProg (b : Nat) : Program :=
  [ mT b (b + 1) none Move.R none,
    mT (b + 1) (b + 2) none Move.L none,
    mT (b + 2) (b + 2) (some (some false)) Move.L none,
    mT (b + 2) (b + 3) (some none) Move.L none,
    mT (b + 3) (b + 4) none Move.L none,
    mT (b + 4) (b + 5) (some (some false)) Move.L none,
    mT (b + 4) (b + 7) (some (some true)) Move.R (some (some false)),
    mT (b + 4) (b + 9) (some none) Move.R none,
    mT (b + 5) (b + 6) none Move.L none,
    mT (b + 6) (b + 4) none Move.L none,
    mT (b + 7) (b + 7) (some (some true)) Move.R none,
    mT (b + 7) (b + 7) (some (some false)) Move.R none,
    mT (b + 7) (b + 8) (some none) Move.R none,
    mT (b + 8) (b + 8) (some (some true)) Move.R none,
    mT (b + 8) (b + 8) (some (some false)) Move.R none,
    mT (b + 8) (b + 1) (some none) Move.R (some (some false)),
    mT (b + 9) (b + 9) (some (some true)) Move.R none,
    mT (b + 9) (b + 9) (some (some false)) Move.R none,
    mT (b + 9) (b + 10) (some none) Move.R none,
    mT (b + 10) (b + 10) (some (some true)) Move.R none,
    mT (b + 10) (b + 10) (some (some false)) Move.R none,
    mT (b + 10) (b + 11) (some none) Move.N none ]

theorem seedFromPairProg_q_range (b : Nat) : ∀ t ∈ seedFromPairProg b, b ≤ t.q ∧ t.q < b + 11 := by
  intro t ht
  simp only [seedFromPairProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem seed_fm_0 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (seedFromPairProg b) (wcfg b xt yt wl c0 wr) = some (mT b (b + 1) none Move.R none) := by
  unfold seedFromPairProg
  rw [firstMatch_pos _ _ _ (enT_any _ _)]

private theorem seed_fm_1 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 1) xt yt wl c0 wr) = some (mT (b + 1) (b + 2) none Move.L none) := by
  unfold seedFromPairProg
  rw [fm_step_ne]
  · rw [firstMatch_pos _ _ _ (enT_any _ _)]
  · simp only [mT_q, wcfg]; omega

private theorem seed_fm_2_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 2) xt yt wl (some false) wr) =
      some (mT (b + 2) (b + 2) (some (some false)) Move.L none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem seed_fm_2_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 2) xt yt wl none wr) =
      some (mT (b + 2) (b + 3) (some none) Move.L none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem seed_fm_3 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 3) xt yt wl c0 wr) =
      some (mT (b + 3) (b + 4) none Move.L none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_any _ _)]

private theorem seed_fm_4_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 4) xt yt wl (some false) wr) =
      some (mT (b + 4) (b + 5) (some (some false)) Move.L none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem seed_fm_4_true (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 4) xt yt wl (some true) wr) =
      some (mT (b + 4) (b + 7) (some (some true)) Move.R (some (some false))) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_no _ _), firstMatch_pos _ _ _ (enT_true _ _)]

private theorem seed_fm_4_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 4) xt yt wl none wr) =
      some (mT (b + 4) (b + 9) (some none) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_neg _ _ _ (enT_true_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem seed_fm_5 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 5) xt yt wl c0 wr) =
      some (mT (b + 5) (b + 6) none Move.L none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_any _ _)]

private theorem seed_fm_6 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 6) xt yt wl c0 wr) =
      some (mT (b + 6) (b + 4) none Move.L none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_any _ _)]

private theorem seed_fm_7_true (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 7) xt yt wl (some true) wr) =
      some (mT (b + 7) (b + 7) (some (some true)) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem seed_fm_7_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 7) xt yt wl (some false) wr) =
      some (mT (b + 7) (b + 7) (some (some false)) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_no _ _), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem seed_fm_7_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 7) xt yt wl none wr) =
      some (mT (b + 7) (b + 8) (some none) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem seed_fm_8_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 8) xt yt wl (some false) wr) =
      some (mT (b + 8) (b + 8) (some (some false)) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_no _ _), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem seed_fm_8_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 8) xt yt wl none wr) =
      some (mT (b + 8) (b + 1) (some none) Move.R (some (some false))) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem seed_fm_9_true (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 9) xt yt wl (some true) wr) =
      some (mT (b + 9) (b + 9) (some (some true)) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem seed_fm_9_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 9) xt yt wl (some false) wr) =
      some (mT (b + 9) (b + 9) (some (some false)) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_no _ _), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem seed_fm_9_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 9) xt yt wl none wr) =
      some (mT (b + 9) (b + 10) (some none) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem seed_fm_10_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 10) xt yt wl (some false) wr) =
      some (mT (b + 10) (b + 10) (some (some false)) Move.R none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_no _ _), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem seed_fm_10_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (seedFromPairProg b) (wcfg (b + 10) xt yt wl none wr) =
      some (mT (b + 10) (b + 11) (some none) Move.N none) := by
  unfold seedFromPairProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

/-- 通用向左跳過 `repS n (some false)` 停在分隔符 `l0`（只須 `some false` 的左移規則） -/
theorem sub_scanL_repF {sub : Program} {lo hi s : Nat} (hlo : lo ≤ s) (hhi : s < hi)
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some false) wr) =
        some (mT s s (some (some false)) Move.L none)) :
    ∀ (n : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 l0 : Sym) (L : List Sym),
      c0 :: wl = repS n (some false) ++ l0 :: L →
      RunsIn sub lo hi n (wcfg s xt yt wl c0 wr)
        (wcfg s xt yt L l0 (repS n (some false) ++ wr)) := by
  intro n
  induction n with
  | zero =>
      intro xt yt wl wr c0 l0 L h
      simp only [repS_zero, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [repS_zero] using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | succ k ih =>
      intro xt yt wl wr c0 l0 L h
      simp only [repS_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfm := hf xt yt (repS k (some false) ++ l0 :: L) wr
      have hap := applyT_L (q := s) (q' := s) (d := some (some false))
        (c0 := some false) (xt := xt) (yt := yt) (repS k (some false) ++ l0 :: L) wr
      have hne : repS k (some false) ++ l0 :: L ≠ [] := by simp
      have hdec : hd (repS k (some false) ++ l0 :: L) :: (repS k (some false) ++ l0 :: L).tail =
          repS k (some false) ++ l0 :: L := by
        cases hlst : repS k (some false) ++ l0 :: L with
        | nil => exact absurd hlst hne
        | cons u us => rfl
      have hrest := ih xt yt (repS k (some false) ++ l0 :: L).tail (some false :: wr)
        (hd (repS k (some false) ++ l0 :: L)) l0 L hdec
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      rw [repS_succ, ← repS_append_single]
      simpa [repS_succ, List.append_assoc] using hjoin

private theorem seed_scan_0 (b : Nat) (xt yt : Tape) (n : Nat) (L wr : List Sym) :
    RunsIn (seedFromPairProg b) b (b + 11) (n + 3)
      (wcfg (b + 1) xt yt (repS n (some false) ++ none :: some false :: L) none wr)
      (wcfg (b + 4) xt yt L.tail (hd L) (some false :: none :: repS n (some false) ++ none :: wr)) := by
  have h1 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
    (seed_fm_1 b xt yt (repS n (some false) ++ none :: some false :: L) wr none)
    (applyT_L (xt := xt) (yt := yt) (repS n (some false) ++ none :: some false :: L) wr)
  have hdec : hd (repS n (some false) ++ none :: some false :: L) ::
      (repS n (some false) ++ none :: some false :: L).tail =
      repS n (some false) ++ none :: some false :: L := by
    cases hlst : repS n (some false) ++ none :: some false :: L with
    | nil => simp at hlst
    | cons _ _ => rfl
  have h2 := sub_scanL_repF (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (s := b + 2)
    (by omega) (by omega) (seed_fm_2_false b) n xt yt _ (none :: wr)
    (hd (repS n (some false) ++ none :: some false :: L)) none (some false :: L) hdec
  have h3 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
    (seed_fm_2_none b xt yt (some false :: L) (repS n (some false) ++ none :: wr))
    (applyT_L (xt := xt) (yt := yt) (some false :: L) (repS n (some false) ++ none :: wr))
  have h4 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
    (seed_fm_3 b xt yt L (none :: repS n (some false) ++ none :: wr) (some false))
    (applyT_L (xt := xt) (yt := yt) L (none :: repS n (some false) ++ none :: wr))
  have hj := RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 h4))
  rw [show 1 + (n + (1 + 1)) = n + 3 by omega] at hj
  exact hj

private theorem seed_skip_done (b : Nat) : ∀ (d : List Bool) (xt yt : Tape) (S wl wr : List Sym) (c0 : Sym),
    c0 :: wl = (List.map some (pairEncodeF d)).reverse ++ S →
    RunsIn (seedFromPairProg b) b (b + 11) (3 * d.length)
      (wcfg (b + 4) xt yt wl c0 wr)
      (wcfg (b + 4) xt yt S.tail (hd S) (List.map some (pairEncodeF d) ++ wr)) := by
  intro d
  induction d with
  | nil =>
      intro xt yt S wl wr c0 h
      simp only [pairEncodeF, List.map_nil, List.reverse_nil, List.nil_append] at h
      rw [← h]
      simpa [pairEncodeF, hd] using RunsIn.zero (wcfg (b + 4) xt yt wl c0 wr)
  | cons x r ih =>
      intro xt yt S wl wr c0 h
      have heq : (List.map some (pairEncodeF (x :: r))).reverse ++ S =
          (List.map some (pairEncodeF r)).reverse ++ (some false :: some x :: some true :: S) := by
        simp [pairEncodeF, pairOfF, List.reverse_cons, List.append_assoc]
      rw [heq] at h
      have h1 := ih xt yt (some false :: some x :: some true :: S) wl wr c0 h
      have h_step1 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_4_false b xt yt (some x :: some true :: S) (List.map some (pairEncodeF r) ++ wr))
        (applyT_L (xt := xt) (yt := yt) (some x :: some true :: S) (List.map some (pairEncodeF r) ++ wr))
      have h_step2 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_5 b xt yt (some true :: S) (some false :: List.map some (pairEncodeF r) ++ wr) (some x))
        (applyT_L (xt := xt) (yt := yt) (some true :: S) (some false :: List.map some (pairEncodeF r) ++ wr))
      have h_step3 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_6 b xt yt S (some x :: some false :: List.map some (pairEncodeF r) ++ wr) (some true))
        (applyT_L (xt := xt) (yt := yt) S (some x :: some false :: List.map some (pairEncodeF r) ++ wr))
      have hjoin := RunsIn.trans h1 (RunsIn.trans h_step1 (RunsIn.trans h_step2 h_step3))
      have heqLen : 3 * r.length + (1 + (1 + 1)) = 3 * (x :: r).length := by
        simp only [List.length_cons]; omega
      rw [heqLen] at hjoin
      simpa [pairEncodeF, pairOfF, hd, List.append_assoc] using hjoin

def seedStepCost (d : Nat) : Nat := 8 * d + 7

def seedLoopSteps : Nat → Nat → Nat
  | 0, d => seedStepCost d
  | t + 1, d => seedStepCost d + seedLoopSteps t (d + 1)

theorem seedLoopSteps_le : ∀ (t d : Nat), seedLoopSteps t d ≤ (t + 1) * (8 * (t + d) + 7) := by
  intro t
  induction t with
  | zero => intro d; simp [seedLoopSteps, seedStepCost]
  | succ k ih =>
      intro d
      have h1 := ih (d + 1)
      have h2 : seedStepCost d = 8 * d + 7 := rfl
      have h3 : k + 1 + d = k + (d + 1) := by omega
      rw [seedLoopSteps, h2]
      calc 8 * d + 7 + seedLoopSteps k (d + 1)
          ≤ 8 * d + 7 + (k + 1) * (8 * (k + (d + 1)) + 7) := Nat.add_le_add_left h1 _
        _ ≤ (k + 2) * (8 * (k + 1 + d) + 7) := by
            have h4 : 8 * d + 7 ≤ 8 * (k + 1 + d) + 7 := by omega
            have h5 : (k + 1) * (8 * (k + (d + 1)) + 7) = (k + 1) * (8 * (k + 1 + d) + 7) := by
              rw [h3]
            have h6 : (8 * (k + 1 + d) + 7) + (k + 1) * (8 * (k + 1 + d) + 7) =
                (k + 2) * (8 * (k + 1 + d) + 7) := by
              rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul (k + 1) 1, Nat.one_mul, Nat.add_comm]
            exact Nat.le_trans (Nat.add_le_add h4 (Nat.le_of_eq h5)) (Nat.le_of_eq h6)

/-- 通用向右跳過 `repS n (some false)` 停在分隔符 `r0` -/
theorem sub_scanR_repF_eq {sub : Program} {lo hi s : Nat} (hlo : lo ≤ s) (hhi : s < hi)
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some false) wr) =
        some (mT s s (some (some false)) Move.R none)) :
    ∀ (n : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 r0 : Sym) (R : List Sym),
      c0 :: wr = repS n (some false) ++ r0 :: R →
      RunsIn sub lo hi n (wcfg s xt yt wl c0 wr)
        (wcfg s xt yt (repS n (some false) ++ wl) r0 R) := by
  intro n
  induction n with
  | zero =>
      intro xt yt wl wr c0 r0 R h
      simp only [repS_zero, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [repS_zero] using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | succ k ih =>
      intro xt yt wl wr c0 r0 R h
      simp only [repS_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfm := hf xt yt wl (repS k (some false) ++ r0 :: R)
      have hap := applyT_R (q := s) (q' := s) (d := some (some false))
        (c0 := some false) (xt := xt) (yt := yt) wl (repS k (some false) ++ r0 :: R)
      have hne : repS k (some false) ++ r0 :: R ≠ [] := by simp
      have hdec : hd (repS k (some false) ++ r0 :: R) :: (repS k (some false) ++ r0 :: R).tail =
          repS k (some false) ++ r0 :: R := by
        cases hlst : repS k (some false) ++ r0 :: R with
        | nil => exact absurd hlst hne
        | cons u us => rfl
      have hrest := ih xt yt (some false :: wl) (repS k (some false) ++ r0 :: R).tail
        (hd (repS k (some false) ++ r0 :: R)) r0 R hdec
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      rw [repS_succ, ← repS_append_single]
      simpa [repS_succ, List.append_assoc] using hjoin

private theorem seed_skip_done_edge (b : Nat) :
    ∀ (d : List Bool) (xt yt : Tape) (wr : List Sym),
      let L := (List.map some (pairEncodeF d)).reverse
      RunsIn (seedFromPairProg b) b (b + 11) (3 * d.length)
        (wcfg (b + 4) xt yt L.tail (hd L) wr)
        (wcfg (b + 4) xt yt [] none (List.map some (pairEncodeF d) ++ wr)) := by
  intro d xt yt wr
  cases d with
  | nil =>
      simpa [pairEncodeF, hd] using RunsIn.zero (wcfg (b + 4) xt yt [] none wr)
  | cons x r =>
      have heqL : (List.map some (pairEncodeF (x :: r))).reverse =
          (List.map some (pairEncodeF r)).reverse ++ [some false, some x, some true] := by
        simp [pairEncodeF, pairOfF, List.reverse_cons, List.append_assoc]
      have hdec : hd ((List.map some (pairEncodeF (x :: r))).reverse) ::
          ((List.map some (pairEncodeF (x :: r))).reverse).tail =
          (List.map some (pairEncodeF r)).reverse ++ [some false, some x, some true] := by
        rw [← heqL]
        cases hlst : (List.map some (pairEncodeF (x :: r))).reverse with
        | nil => simp [heqL] at hlst
        | cons u us => rfl
      have h1 := seed_skip_done b r xt yt [some false, some x, some true]
        ((List.map some (pairEncodeF (x :: r))).reverse).tail wr
        (hd (List.map some (pairEncodeF (x :: r))).reverse) hdec
      have hs1 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_4_false b xt yt [some x, some true] (List.map some (pairEncodeF r) ++ wr))
        (applyT_L (xt := xt) (yt := yt) [some x, some true] (List.map some (pairEncodeF r) ++ wr))
      have hs2 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_5 b xt yt [some true] (some false :: List.map some (pairEncodeF r) ++ wr) (some x))
        (applyT_L (xt := xt) (yt := yt) [some true] (some false :: List.map some (pairEncodeF r) ++ wr))
      have hs3 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_6 b xt yt [] (some x :: some false :: List.map some (pairEncodeF r) ++ wr) (some true))
        (applyT_L (xt := xt) (yt := yt) [] (some x :: some false :: List.map some (pairEncodeF r) ++ wr))
      have hjoin := RunsIn.trans h1 (RunsIn.trans hs1 (RunsIn.trans hs2 hs3))
      have heqLen : 3 * r.length + (1 + (1 + 1)) = 3 * (x :: r).length := by
        simp only [List.length_cons]; omega
      rw [heqLen] at hjoin
      simpa [pairEncodeF, pairOfF, hd, List.append_assoc] using hjoin

private theorem pairEncode_append (a b : List Bool) :
    pairEncode (a ++ b) = pairEncode a ++ pairEncode b := by
  induction a with
  | nil => rfl
  | cons x r ih => simp [pairEncode, ih, List.append_assoc]

private theorem pairEncode_snoc (l : List Bool) (x : Bool) :
    (List.map some (pairEncode (l ++ [x]))).reverse =
      [some true, some x, some true] ++ (List.map some (pairEncode l)).reverse := by
  rw [pairEncode_append]
  simp [pairEncode, pairOf]

private theorem pairEncodeF_cons_rev (x : Bool) (d : List Bool) :
    (List.map some (pairEncodeF d)).reverse ++ [some false, some x, some true] =
      (List.map some (pairEncodeF (x :: d))).reverse := by
  simp [pairEncodeF, pairOfF, List.reverse_cons, List.append_assoc]

private theorem seedLoop_run (b : Nat) : ∀ (revTodo done : List Bool) (xt yt : Tape) (wr : List Sym),
    blL wr →
    ∃ wr', blL wr' ∧
      RunsIn (seedFromPairProg b) b (b + 11) (seedLoopSteps revTodo.length done.length)
        (wcfg (b + 1) xt yt
          (repS done.length (some false) ++ none :: some false ::
            (List.map some (pairEncodeF done)).reverse ++
            (List.map some (pairEncode revTodo.reverse)).reverse)
          none wr)
        (wcfg (b + 11) xt yt
          (repS (revTodo.length + done.length) (some false) ++ none :: some false ::
            (List.map some (pairEncodeF (revTodo.reverse ++ done))).reverse ++ [none])
          none wr') := by
  intro revTodo
  induction revTodo with
  | nil =>
      intro done xt yt wr hwr
      refine ⟨wr, hwr, ?_⟩
      simp only [List.length_nil, List.reverse_nil, pairEncode, List.map_nil, List.append_nil,
        List.nil_append, Nat.zero_add, seedLoopSteps, seedStepCost]
      let L := (List.map some (pairEncodeF done)).reverse
      have h0 := seed_scan_0 b xt yt done.length L wr
      have h1 := seed_skip_done_edge b done xt yt (some false :: none :: repS done.length (some false) ++ none :: wr)
      have h2 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_4_none b xt yt [] (List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr))
        (applyT_R (xt := xt) (yt := yt) [] (List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr))
      let A := List.map some (pairEncodeF done) ++ [some false]
      have hnbA : nbL A := nbL_append (nbL_pairEncodeF done) (nbL_singleton (by simp))
      have hdecA : hd A :: A.tail ++ (none :: repS done.length (some false) ++ none :: wr) =
          A ++ none :: (repS done.length (some false) ++ none :: wr) := by
        simp only [A]
        cases hlst : List.map some (pairEncodeF done) with
        | nil => rfl
        | cons u us => rfl
      have h3_raw := sub_scanR_eq (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (s := b + 9)
        (by omega) (by omega) (seed_fm_9_true b) (seed_fm_9_false b) A hnbA xt yt [none]
        (A.tail ++ none :: repS done.length (some false) ++ none :: wr) (hd A) none
        (repS done.length (some false) ++ none :: wr) (by simpa [List.append_assoc] using hdecA)
      have h3 : RunsIn (seedFromPairProg b) b (b + 11) (3 * done.length + 1)
          (wcfg (b + 9) xt yt [none] (hd A) (A.tail ++ none :: repS done.length (some false) ++ none :: wr))
          (wcfg (b + 9) xt yt (some false :: L ++ [none]) none (repS done.length (some false) ++ none :: wr)) := by
        have hlenA : A.length = 3 * done.length + 1 := by
          simp [A, pairEncodeF_len]
        have hrevA : A.reverse ++ [none] = some false :: L ++ [none] := by
          simp [A, L, List.reverse_append]
        rw [hlenA, hrevA] at h3_raw
        exact h3_raw
      have h2' : RunsIn (seedFromPairProg b) b (b + 11) 1
          (wcfg (b + 4) xt yt [] none (List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr))
          (wcfg (b + 9) xt yt [none] (hd A) (A.tail ++ none :: repS done.length (some false) ++ none :: wr)) := by
        have hA_dec : hd A :: A.tail = A := hd_cons_tail (by simp [A])
        have hA_eq : List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr =
            hd A :: A.tail ++ (none :: repS done.length (some false) ++ none :: wr) := by
          rw [hA_dec]; simp [A, List.append_assoc]
        exact RunsIn.cast rfl (by rw [hA_eq]; simp [hd, List.append_assoc]) h2
      have h4 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_9_none b xt yt (some false :: L ++ [none]) (repS done.length (some false) ++ none :: wr))
        (applyT_R (xt := xt) (yt := yt) (some false :: L ++ [none]) (repS done.length (some false) ++ none :: wr))
      have hdecR : hd (repS done.length (some false) ++ none :: wr) ::
          (repS done.length (some false) ++ none :: wr).tail =
          repS done.length (some false) ++ none :: wr := hd_cons_tail (by simp)
      have h5 := sub_scanR_repF_eq (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (s := b + 10)
        (by omega) (by omega) (seed_fm_10_false b) done.length xt yt (none :: some false :: L ++ [none])
        (repS done.length (some false) ++ none :: wr).tail
        (hd (repS done.length (some false) ++ none :: wr)) none wr hdecR
      have h6 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_10_none b xt yt (repS done.length (some false) ++ none :: some false :: L ++ [none]) wr)
        (applyT_N (xt := xt) (yt := yt) (repS done.length (some false) ++ none :: some false :: L ++ [none]) wr)
      have h456 := RunsIn.trans_eq h4 (by simp [List.append_assoc]) (RunsIn.trans_eq h5 (by simp [List.append_assoc]) h6)
      have hjoin := RunsIn.trans_eq h0 (by simp [L, List.tail_reverse, List.append_assoc])
        (RunsIn.trans_eq h1 (by simp [List.append_assoc])
          (RunsIn.trans_eq h2' (by simp [A, List.append_assoc])
            (RunsIn.trans_eq h3 (by simp [A, List.append_assoc]) h456)))
      have hstepEq : done.length + 3 + (3 * done.length + (1 + (3 * done.length + 1 + (1 + (done.length + 1))))) =
          8 * done.length + 7 := by omega
      rw [hstepEq] at hjoin
      simpa [L, List.append_assoc] using hjoin
  | cons x r ih =>
      intro done xt yt wr hwr
      let S := [some true, some x, some true] ++ (List.map some (pairEncode r.reverse)).reverse
      let L := (List.map some (pairEncodeF done)).reverse ++ S
      have hrevTodo : (List.map some (pairEncode (x :: r).reverse)).reverse = S := by
        rw [List.reverse_cons]
        exact pairEncode_snoc r.reverse x
      have hdecL : hd L :: L.tail = L := hd_cons_tail (by simp [L, S])
      have h0 := seed_scan_0 b xt yt done.length L wr
      have h1 := seed_skip_done b done xt yt S L.tail
        (some false :: none :: repS done.length (some false) ++ none :: wr) (hd L) (by simpa [L] using hdecL)
      have hstep4 : RunsIn (seedFromPairProg b) b (b + 11) 1
          (wcfg (b + 4) xt yt S.tail (hd S)
            (List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr))
          (wcfg (b + 7) xt yt
            (some false :: some x :: some true :: (List.map some (pairEncode r.reverse)).reverse)
            (hd (List.map some (pairEncodeF done) ++ [some false]))
            ((List.map some (pairEncodeF done) ++ [some false]).tail ++
              none :: repS done.length (some false) ++ none :: wr)) := by
        have hfm := seed_fm_4_true b xt yt
          ([some x, some true] ++ (List.map some (pairEncode r.reverse)).reverse)
          (List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr)
        have hap := applyT_wR (q := b + 4) (q' := b + 7) (d := some (some true))
          (b := some false) (c0 := some true) (xt := xt) (yt := yt)
          ([some x, some true] ++ (List.map some (pairEncode r.reverse)).reverse)
          (List.map some (pairEncodeF done) ++ some false :: none :: repS done.length (some false) ++ none :: wr)
        have hsingle := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega) hfm hap
        refine RunsIn.cast (by simp [S, hd]) ?_ hsingle
        cases List.map some (pairEncodeF done) with
        | nil => simp [hd, List.append_assoc]
        | cons u us => simp [hd, List.append_assoc]
      let A' := List.map some (pairEncodeF done) ++ [some false]
      have hnbA' : nbL A' := nbL_append (nbL_pairEncodeF done) (nbL_singleton (by simp))
      have hdecA' : hd A' :: A'.tail ++ (none :: repS done.length (some false) ++ none :: wr) =
          A' ++ none :: (repS done.length (some false) ++ none :: wr) := by
        simpa [A', List.append_assoc] using congrArg (· ++ none :: repS done.length (some false) ++ none :: wr)
          (hd_cons_tail (l := A') (by simp [A']))
      let W7 := some false :: some x :: some true :: (List.map some (pairEncode r.reverse)).reverse
      have h5_raw := sub_scanR_eq (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (s := b + 7)
        (by omega) (by omega) (seed_fm_7_true b) (seed_fm_7_false b) A' hnbA' xt yt W7
        (A'.tail ++ none :: repS done.length (some false) ++ none :: wr) (hd A') none
        (repS done.length (some false) ++ none :: wr) (by simpa [List.append_assoc] using hdecA')
      have hlenA' : A'.length = 3 * done.length + 1 := by simp [A', pairEncodeF_len]
      have hrevW7 : A'.reverse ++ W7 =
          some false :: (List.map some (pairEncodeF (x :: done))).reverse ++
          (List.map some (pairEncode r.reverse)).reverse := by
        calc A'.reverse ++ W7
            = some false :: ((List.map some (pairEncodeF done)).reverse ++
                [some false, some x, some true]) ++
                (List.map some (pairEncode r.reverse)).reverse := by
              simp [A', W7, List.reverse_append, List.append_assoc]
          _ = some false :: (List.map some (pairEncodeF (x :: done))).reverse ++
                (List.map some (pairEncode r.reverse)).reverse := by
              rw [pairEncodeF_cons_rev]
      have h5 : RunsIn (seedFromPairProg b) b (b + 11) (3 * done.length + 1)
          (wcfg (b + 7) xt yt W7 (hd A') (A'.tail ++ none :: repS done.length (some false) ++ none :: wr))
          (wcfg (b + 7) xt yt
            (some false :: (List.map some (pairEncodeF (x :: done))).reverse ++
              (List.map some (pairEncode r.reverse)).reverse)
            none (repS done.length (some false) ++ none :: wr)) := by
        rw [hlenA', hrevW7] at h5_raw
        exact h5_raw
      have h6 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_7_none b xt yt
          (some false :: (List.map some (pairEncodeF (x :: done))).reverse ++
            (List.map some (pairEncode r.reverse)).reverse)
          (repS done.length (some false) ++ none :: wr))
        (applyT_R (xt := xt) (yt := yt)
          (some false :: (List.map some (pairEncodeF (x :: done))).reverse ++
            (List.map some (pairEncode r.reverse)).reverse)
          (repS done.length (some false) ++ none :: wr))
      have hdecR : hd (repS done.length (some false) ++ none :: wr) ::
          (repS done.length (some false) ++ none :: wr).tail =
          repS done.length (some false) ++ none :: wr := hd_cons_tail (by simp)
      have h7 := sub_scanR_repF_eq (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (s := b + 8)
        (by omega) (by omega) (seed_fm_8_false b) done.length xt yt
        (none :: some false :: (List.map some (pairEncodeF (x :: done))).reverse ++
          (List.map some (pairEncode r.reverse)).reverse)
        (repS done.length (some false) ++ none :: wr).tail
        (hd (repS done.length (some false) ++ none :: wr)) none wr hdecR
      have h8 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
        (seed_fm_8_none b xt yt
          (repS done.length (some false) ++ none :: some false ::
            (List.map some (pairEncodeF (x :: done))).reverse ++
            (List.map some (pairEncode r.reverse)).reverse) wr)
        (applyT_wR (b := some false) (xt := xt) (yt := yt)
          (repS done.length (some false) ++ none :: some false ::
            (List.map some (pairEncodeF (x :: done))).reverse ++
            (List.map some (pairEncode r.reverse)).reverse) wr)
      have hhd_wr : hd wr = none := blL_hd hwr
      obtain ⟨wr', hwr', hrest⟩ := ih (x :: done) xt yt wr.tail (blL_tail hwr)
      refine ⟨wr', hwr', ?_⟩
      have hone : RunsIn (seedFromPairProg b) b (b + 11) (seedStepCost done.length)
          (wcfg (b + 1) xt yt
            (repS done.length (some false) ++ none :: some false :: L)
            none wr)
          (wcfg (b + 1) xt yt
            (repS (done.length + 1) (some false) ++ none :: some false ::
              (List.map some (pairEncodeF (x :: done))).reverse ++
              (List.map some (pairEncode r.reverse)).reverse)
            none wr.tail) := by
        have hj := RunsIn.trans_eq h0 (by simp [List.append_assoc])
          (RunsIn.trans_eq h1 (by simp [List.append_assoc])
            (RunsIn.trans_eq hstep4 (by simp [W7, A', List.append_assoc])
              (RunsIn.trans_eq h5 (by simp [List.append_assoc])
                (RunsIn.trans_eq h6 (by simp [List.append_assoc])
                  (RunsIn.trans_eq h7 (by simp [List.append_assoc]) h8)))))
        have hstepEq : done.length + 3 + (3 * done.length + (1 + (3 * done.length + 1 + (1 + (done.length + 1))))) =
            seedStepCost done.length := by simp [seedStepCost]; omega
        rw [hstepEq, hhd_wr] at hj
        exact RunsIn.cast (by simp [List.append_assoc]) (by simp [repS_succ, List.append_assoc]) hj
      have htotal := RunsIn.trans_eq hone (by simp [List.append_assoc]) hrest
      rw [show (x :: r).length = r.length + 1 from rfl, seedLoopSteps]
      have hlenEq : r.length + (done.length + 1) = r.length + 1 + done.length := by omega
      have hlistEq : r.reverse ++ x :: done = (x :: r).reverse ++ done := by
        simp [List.reverse_cons, List.append_assoc]
      have hdoneLen : (x :: done).length = done.length + 1 := rfl
      have hrevS : (List.map some (pairEncode (r.reverse ++ [x]))).reverse = S := by
        simpa [List.reverse_cons] using hrevTodo
      refine RunsIn.cast ?_ ?_ (by rw [hdoneLen, hlenEq, hlistEq] at htotal; exact htotal)
      · simp [L, hrevS, List.append_assoc]
      · simp [List.append_assoc]

theorem seedFromPairProg_run (b : Nat) (bits : List Bool) (xt yt : Tape) (wr : List Sym)
    (hwr : blL wr) :
    ∃ wr', blL wr' ∧
      RunsIn (seedFromPairProg b) b (b + 11) (1 + seedLoopSteps bits.length 0)
        (wcfg b xt yt (some false :: (List.map some (pairEncode bits)).reverse) none wr)
        (wcfg (b + 11) xt yt
          (repS bits.length (some false) ++ none :: some false ::
            (List.map some (pairEncodeF bits)).reverse ++ [none])
          none wr') := by
  have h0 := RunsIn.singleW (sub := seedFromPairProg b) (lo := b) (hi := b + 11) (by omega) (by omega)
    (seed_fm_0 b xt yt (some false :: (List.map some (pairEncode bits)).reverse) wr none)
    (applyT_R (xt := xt) (yt := yt) (some false :: (List.map some (pairEncode bits)).reverse) wr)
  obtain ⟨wr', hwr', hloop⟩ := seedLoop_run b bits.reverse [] xt yt wr.tail (blL_tail hwr)
  refine ⟨wr', hwr', ?_⟩
  rw [blL_hd hwr] at h0
  simp only [List.length_nil, List.length_reverse, List.reverse_reverse, repS_zero,
    List.nil_append, pairEncodeF, List.map_nil, List.reverse_nil, List.append_nil,
    Nat.add_zero] at hloop
  exact RunsIn.trans h0 hloop

-- ═════════════════ 8.6 通用單符號掃描 + 階段 4（複製與乘法） ═════════════════

theorem sub_scanL_rep_eq {sub : Program} {lo hi s : Nat} (target : Bool)
    (hlo : lo ≤ s) (hhi : s < hi)
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some target) wr) =
        some (mT s s (some (some target)) Move.L none)) :
    ∀ (n : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 l0 : Sym) (L : List Sym),
      c0 :: wl = repS n (some target) ++ l0 :: L →
      RunsIn sub lo hi n (wcfg s xt yt wl c0 wr)
        (wcfg s xt yt L l0 (repS n (some target) ++ wr)) := by
  intro n
  induction n with
  | zero =>
      intro xt yt wl wr c0 l0 L h
      simp only [repS_zero, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [repS_zero] using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | succ k ih =>
      intro xt yt wl wr c0 l0 L h
      simp only [repS_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfm := hf xt yt (repS k (some target) ++ l0 :: L) wr
      have hap := applyT_L (q := s) (q' := s) (d := some (some target))
        (c0 := some target) (xt := xt) (yt := yt) (repS k (some target) ++ l0 :: L) wr
      have hne : repS k (some target) ++ l0 :: L ≠ [] := by simp
      have hdec : hd (repS k (some target) ++ l0 :: L) :: (repS k (some target) ++ l0 :: L).tail =
          repS k (some target) ++ l0 :: L := by
        cases hlst : repS k (some target) ++ l0 :: L with
        | nil => exact absurd hlst hne
        | cons u us => rfl
      have hrest := ih xt yt (repS k (some target) ++ l0 :: L).tail (some target :: wr)
        (hd (repS k (some target) ++ l0 :: L)) l0 L hdec
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      rw [repS_succ, ← repS_append_single]
      simpa [repS_succ, List.append_assoc] using hjoin

theorem sub_scanR_rep_eq {sub : Program} {lo hi s : Nat} (target : Bool)
    (hlo : lo ≤ s) (hhi : s < hi)
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some target) wr) =
        some (mT s s (some (some target)) Move.R none)) :
    ∀ (n : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 r0 : Sym) (R : List Sym),
      c0 :: wr = repS n (some target) ++ r0 :: R →
      RunsIn sub lo hi n (wcfg s xt yt wl c0 wr)
        (wcfg s xt yt (repS n (some target) ++ wl) r0 R) := by
  intro n
  induction n with
  | zero =>
      intro xt yt wl wr c0 r0 R h
      simp only [repS_zero, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [repS_zero] using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | succ k ih =>
      intro xt yt wl wr c0 r0 R h
      simp only [repS_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfm := hf xt yt wl (repS k (some target) ++ r0 :: R)
      have hap := applyT_R (q := s) (q' := s) (d := some (some target))
        (c0 := some target) (xt := xt) (yt := yt) wl (repS k (some target) ++ r0 :: R)
      have hne : repS k (some target) ++ r0 :: R ≠ [] := by simp
      have hdec : hd (repS k (some target) ++ r0 :: R) :: (repS k (some target) ++ r0 :: R).tail =
          repS k (some target) ++ r0 :: R := by
        cases hlst : repS k (some target) ++ r0 :: R with
        | nil => exact absurd hlst hne
        | cons u us => rfl
      have hrest := ih xt yt (some target :: wl) (repS k (some target) ++ r0 :: R).tail
        (hd (repS k (some target) ++ r0 :: R)) r0 R hdec
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      rw [repS_succ, ← repS_append_single]
      simpa [repS_succ, List.append_assoc] using hjoin

theorem sub_scanR_flip_eq {sub : Program} {lo hi s : Nat} (src dst : Bool)
    (hlo : lo ≤ s) (hhi : s < hi)
    (hf : ∀ xt yt wl wr, firstMatch sub (wcfg s xt yt wl (some src) wr) =
        some (mT s s (some (some src)) Move.R (Option.some (some dst)))) :
    ∀ (n : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 r0 : Sym) (R : List Sym),
      c0 :: wr = repS n (some src) ++ r0 :: R →
      RunsIn sub lo hi n (wcfg s xt yt wl c0 wr)
        (wcfg s xt yt (repS n (some dst) ++ wl) r0 R) := by
  intro n
  induction n with
  | zero =>
      intro xt yt wl wr c0 r0 R h
      simp only [repS_zero, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [repS_zero] using RunsIn.zero (wcfg s xt yt wl c0 wr)
  | succ k ih =>
      intro xt yt wl wr c0 r0 R h
      simp only [repS_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfm := hf xt yt wl (repS k (some src) ++ r0 :: R)
      have hap := applyT_wR (q := s) (q' := s) (d := some (some src))
        (b := some dst) (c0 := some src) (xt := xt) (yt := yt) wl (repS k (some src) ++ r0 :: R)
      have hne : repS k (some src) ++ r0 :: R ≠ [] := by simp
      have hdec : hd (repS k (some src) ++ r0 :: R) :: (repS k (some src) ++ r0 :: R).tail =
          repS k (some src) ++ r0 :: R := by
        cases hlst : repS k (some src) ++ r0 :: R with
        | nil => exact absurd hlst hne
        | cons u us => rfl
      have hrest := ih xt yt (some dst :: wl) (repS k (some src) ++ r0 :: R).tail
        (hd (repS k (some src) ++ r0 :: R)) r0 R hdec
      have hjoin := RunsIn.stepW hlo hhi hfm hap hrest
      rw [repS_succ, ← repS_append_single]
      simpa [repS_succ, List.append_assoc] using hjoin

/-- 通用複製子程式 `appendCopyProg b exit`：把 `0^K ++ [none] ++ 0^B ++ [none] ++ L`
    變成 `0^(K + B) ++ [none] ++ 0^B ++ [none] ++ L`；佔用狀態 `[b, b + 7)`，出口 `exit`。 -/
def appendCopyProg (b exit : Nat) : Program :=
  [ mT b (b + 1) none Move.L none,
    mT (b + 1) (b + 1) (some (some false)) Move.L none,
    mT (b + 1) (b + 2) (some none) Move.L none,
    mT (b + 2) (b + 2) (some (some true)) Move.L none,
    mT (b + 2) (b + 3) (some (some false)) Move.R (some (some true)),
    mT (b + 2) (b + 5) (some none) Move.R none,
    mT (b + 3) (b + 3) (some (some true)) Move.R none,
    mT (b + 3) (b + 4) (some none) Move.R none,
    mT (b + 4) (b + 4) (some (some false)) Move.R none,
    mT (b + 4) b (some none) Move.R (some (some false)),
    mT (b + 5) (b + 5) (some (some true)) Move.R (some (some false)),
    mT (b + 5) (b + 6) (some none) Move.R none,
    mT (b + 6) (b + 6) (some (some false)) Move.R none,
    mT (b + 6) exit (some none) Move.N none ]

theorem appendCopyProg_q_range (b exit : Nat) :
    ∀ t ∈ appendCopyProg b exit, b ≤ t.q ∧ t.q < b + 7 := by
  intro t ht
  simp only [appendCopyProg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem ac_fm_0 (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (appendCopyProg b exit) (wcfg b xt yt wl c0 wr) =
      some (mT b (b + 1) none Move.L none) := by
  unfold appendCopyProg
  rw [firstMatch_pos _ _ _ (enT_any _ _)]

private theorem ac_fm_1_false (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 1) xt yt wl (some false) wr) =
      some (mT (b + 1) (b + 1) (some (some false)) Move.L none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem ac_fm_1_none (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 1) xt yt wl none wr) =
      some (mT (b + 1) (b + 2) (some none) Move.L none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem ac_fm_2_true (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 2) xt yt wl (some true) wr) =
      some (mT (b + 2) (b + 2) (some (some true)) Move.L none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem ac_fm_2_false (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 2) xt yt wl (some false) wr) =
      some (mT (b + 2) (b + 3) (some (some false)) Move.R (some (some true))) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_no _ _), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem ac_fm_2_none (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 2) xt yt wl none wr) =
      some (mT (b + 2) (b + 5) (some none) Move.R none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem ac_fm_3_true (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 3) xt yt wl (some true) wr) =
      some (mT (b + 3) (b + 3) (some (some true)) Move.R none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem ac_fm_3_none (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 3) xt yt wl none wr) =
      some (mT (b + 3) (b + 4) (some none) Move.R none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem ac_fm_4_false (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 4) xt yt wl (some false) wr) =
      some (mT (b + 4) (b + 4) (some (some false)) Move.R none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem ac_fm_4_none (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 4) xt yt wl none wr) =
      some (mT (b + 4) b (some none) Move.R (some (some false))) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem ac_fm_5_true (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 5) xt yt wl (some true) wr) =
      some (mT (b + 5) (b + 5) (some (some true)) Move.R (some (some false))) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem ac_fm_5_none (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 5) xt yt wl none wr) =
      some (mT (b + 5) (b + 6) (some none) Move.R none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem ac_fm_6_false (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 6) xt yt wl (some false) wr) =
      some (mT (b + 6) (b + 6) (some (some false)) Move.R none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem ac_fm_6_none (b exit : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (appendCopyProg b exit) (wcfg (b + 6) xt yt wl none wr) =
      some (mT (b + 6) exit (some none) Move.N none) := by
  unfold appendCopyProg
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

def appendCopyStepCost (K d : Nat) : Nat := 2 * K + 4 * d + 5

def appendCopySteps : Nat → Nat → Nat → Nat
  | 0, K, d => appendCopyStepCost K d
  | t + 1, K, d => appendCopyStepCost K d + appendCopySteps t K (d + 1)

theorem appendCopySteps_le : ∀ (t K d : Nat),
    appendCopySteps t K d ≤ (t + 1) * (2 * K + 4 * (t + d) + 5) := by
  intro t
  induction t with
  | zero => intro K d; simp [appendCopySteps, appendCopyStepCost]
  | succ k ih =>
      intro K d
      have h1 := ih K (d + 1)
      have h2 : appendCopyStepCost K d = 2 * K + 4 * d + 5 := rfl
      have h3 : k + 1 + d = k + (d + 1) := by omega
      rw [appendCopySteps, h2]
      calc 2 * K + 4 * d + 5 + appendCopySteps k K (d + 1)
          ≤ 2 * K + 4 * d + 5 + (k + 1) * (2 * K + 4 * (k + (d + 1)) + 5) :=
            Nat.add_le_add_left h1 _
        _ ≤ (k + 2) * (2 * K + 4 * (k + 1 + d) + 5) := by
            have h4 : 2 * K + 4 * d + 5 ≤ 2 * K + 4 * (k + 1 + d) + 5 := by omega
            have h5 : (k + 1) * (2 * K + 4 * (k + (d + 1)) + 5) =
                (k + 1) * (2 * K + 4 * (k + 1 + d) + 5) := by rw [h3]
            have h6 : 2 * K + 4 * (k + 1 + d) + 5 +
                (k + 1) * (2 * K + 4 * (k + 1 + d) + 5) =
                (k + 2) * (2 * K + 4 * (k + 1 + d) + 5) := by
              rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul (k + 1) 1, Nat.one_mul, Nat.add_comm]
            exact Nat.le_trans (Nat.add_le_add h4 (Nat.le_of_eq h5)) (Nat.le_of_eq h6)

private theorem appendCopyLoop (b exit : Nat) :
    ∀ (todo K done : Nat) (xt yt : Tape) (L wr : List Sym), blL wr →
      ∃ wr', blL wr' ∧
        RunsIn (appendCopyProg b exit) b (b + 7) (appendCopySteps todo K done)
          (wcfg b xt yt (repS (K + done) (some false) ++ none :: repS done (some true) ++
            repS todo (some false) ++ none :: L) none wr)
          (wcfg exit xt yt (repS (K + (todo + done)) (some false) ++ none ::
            repS (todo + done) (some false) ++ none :: L) none wr') := by
  intro todo
  induction todo with
  | zero =>
      intro K done xt yt L wr hwr
      refine ⟨wr, hwr, ?_⟩
      simp only [repS_zero, List.nil_append, Nat.zero_add, appendCopySteps, appendCopyStepCost]
      let W1 := repS (K + done) (some false) ++ none :: repS done (some true) ++ none :: L
      have h0 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_0 b exit xt yt W1 wr none) (applyT_L (xt := xt) (yt := yt) W1 wr)
      have hdec1 : hd W1 :: W1.tail = repS (K + done) (some false) ++ none :: (repS done (some true) ++ none :: L) := by
        simpa [W1, List.append_assoc] using hd_cons_tail (l := W1) (by simp [W1])
      have h1 := sub_scanL_rep_eq false (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 1) (by omega) (by omega) (ac_fm_1_false b exit)
        (K + done) xt yt W1.tail (none :: wr) (hd W1) none (repS done (some true) ++ none :: L) hdec1
      have h2 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_1_none b exit xt yt (repS done (some true) ++ none :: L) (repS (K + done) (some false) ++ none :: wr))
        (applyT_L (xt := xt) (yt := yt) (repS done (some true) ++ none :: L) (repS (K + done) (some false) ++ none :: wr))
      let W2 := repS done (some true) ++ none :: L
      have hdec2 : hd W2 :: W2.tail = repS done (some true) ++ none :: L := hd_cons_tail (by simp [W2])
      have h3 := sub_scanL_rep_eq true (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 2) (by omega) (by omega) (ac_fm_2_true b exit)
        done xt yt W2.tail (none :: repS (K + done) (some false) ++ none :: wr)
        (hd W2) none L hdec2
      have h4 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_2_none b exit xt yt L (repS done (some true) ++ none :: repS (K + done) (some false) ++ none :: wr))
        (applyT_R (xt := xt) (yt := yt) L (repS done (some true) ++ none :: repS (K + done) (some false) ++ none :: wr))
      let R5 := repS done (some true) ++ none :: repS (K + done) (some false) ++ none :: wr
      have hdec5 : hd R5 :: R5.tail = repS done (some true) ++ none :: (repS (K + done) (some false) ++ none :: wr) := by
        simpa [R5, List.append_assoc] using hd_cons_tail (l := R5) (by simp [R5])
      have h5 := sub_scanR_flip_eq true false (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 5) (by omega) (by omega) (ac_fm_5_true b exit)
        done xt yt (none :: L) R5.tail (hd R5) none (repS (K + done) (some false) ++ none :: wr) hdec5
      have h6 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_5_none b exit xt yt (repS done (some false) ++ none :: L) (repS (K + done) (some false) ++ none :: wr))
        (applyT_R (xt := xt) (yt := yt) (repS done (some false) ++ none :: L) (repS (K + done) (some false) ++ none :: wr))
      let R6 := repS (K + done) (some false) ++ none :: wr
      have hdec6 : hd R6 :: R6.tail = repS (K + done) (some false) ++ none :: wr := hd_cons_tail (by simp [R6])
      have h7 := sub_scanR_rep_eq false (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 6) (by omega) (by omega) (ac_fm_6_false b exit)
        (K + done) xt yt (none :: repS done (some false) ++ none :: L) R6.tail (hd R6) none wr hdec6
      have h8 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_6_none b exit xt yt (repS (K + done) (some false) ++ none :: repS done (some false) ++ none :: L) wr)
        (applyT_N (xt := xt) (yt := yt) (repS (K + done) (some false) ++ none :: repS done (some false) ++ none :: L) wr)
      have h78 := RunsIn.trans_eq h7 (by simp [List.append_assoc]) h8
      have hjoin := RunsIn.trans_eq h0 (by simp [W1, List.append_assoc])
        (RunsIn.trans_eq h1 (by simp [List.append_assoc])
          (RunsIn.trans_eq h2 (by simp [W2, List.append_assoc])
            (RunsIn.trans_eq h3 (by simp [List.append_assoc])
              (RunsIn.trans_eq h4 (by simp [R5, List.append_assoc])
                (RunsIn.trans_eq h5 (by simp [List.append_assoc])
                  (RunsIn.trans_eq h6 (by simp [R6, List.append_assoc]) h78))))))
      have hstep : 1 + (K + done + (1 + (done + (1 + (done + (1 + (K + done + 1))))))) =
          2 * K + 4 * done + 5 := by omega
      rw [hstep] at hjoin
      simpa [W1, W2, R5, R6, List.append_assoc] using hjoin
  | succ t ih =>
      intro K done xt yt L wr hwr
      let Rest := repS done (some true) ++ repS (t + 1) (some false) ++ none :: L
      let W1 := repS (K + done) (some false) ++ none :: Rest
      have h0 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_0 b exit xt yt W1 wr none) (applyT_L (xt := xt) (yt := yt) W1 wr)
      have hdec1 : hd W1 :: W1.tail = repS (K + done) (some false) ++ none :: Rest := by
        simpa [W1, Rest, List.append_assoc] using hd_cons_tail (l := W1) (by simp [W1])
      have h1 := sub_scanL_rep_eq false (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 1) (by omega) (by omega) (ac_fm_1_false b exit)
        (K + done) xt yt W1.tail (none :: wr) (hd W1) none Rest hdec1
      have h2 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_1_none b exit xt yt Rest (repS (K + done) (some false) ++ none :: wr))
        (applyT_L (xt := xt) (yt := yt) Rest (repS (K + done) (some false) ++ none :: wr))
      have hdec2 : hd Rest :: Rest.tail =
          repS done (some true) ++ some false :: (repS t (some false) ++ none :: L) := by
        simpa [Rest, repS_succ, List.cons_append, List.append_assoc] using hd_cons_tail (l := Rest) (by simp [Rest])
      have h3 := sub_scanL_rep_eq true (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 2) (by omega) (by omega) (ac_fm_2_true b exit)
        done xt yt Rest.tail (none :: repS (K + done) (some false) ++ none :: wr)
        (hd Rest) (some false) (repS t (some false) ++ none :: L) hdec2
      have h4 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_2_false b exit xt yt (repS t (some false) ++ none :: L)
          (repS done (some true) ++ none :: repS (K + done) (some false) ++ none :: wr))
        (applyT_wR (b := some true) (xt := xt) (yt := yt) (repS t (some false) ++ none :: L)
          (repS done (some true) ++ none :: repS (K + done) (some false) ++ none :: wr))
      let R3 := repS done (some true) ++ none :: repS (K + done) (some false) ++ none :: wr
      have hdec3 : hd R3 :: R3.tail =
          repS done (some true) ++ none :: (repS (K + done) (some false) ++ none :: wr) := by
        simpa [R3, List.append_assoc] using hd_cons_tail (l := R3) (by simp [R3])
      have h5 := sub_scanR_rep_eq true (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 3) (by omega) (by omega) (ac_fm_3_true b exit)
        done xt yt (some true :: repS t (some false) ++ none :: L) R3.tail
        (hd R3) none (repS (K + done) (some false) ++ none :: wr) hdec3
      have h6 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_3_none b exit xt yt
          (repS done (some true) ++ some true :: repS t (some false) ++ none :: L)
          (repS (K + done) (some false) ++ none :: wr))
        (applyT_R (xt := xt) (yt := yt)
          (repS done (some true) ++ some true :: repS t (some false) ++ none :: L)
          (repS (K + done) (some false) ++ none :: wr))
      let R4 := repS (K + done) (some false) ++ none :: wr
      have hdec4 : hd R4 :: R4.tail = repS (K + done) (some false) ++ none :: wr := hd_cons_tail (by simp [R4])
      have h7 := sub_scanR_rep_eq false (sub := appendCopyProg b exit) (lo := b) (hi := b + 7)
        (s := b + 4) (by omega) (by omega) (ac_fm_4_false b exit)
        (K + done) xt yt
        (none :: repS done (some true) ++ some true :: repS t (some false) ++ none :: L)
        R4.tail (hd R4) none wr hdec4
      have h8 := RunsIn.singleW (sub := appendCopyProg b exit) (lo := b) (hi := b + 7) (by omega) (by omega)
        (ac_fm_4_none b exit xt yt
          (repS (K + done) (some false) ++ none :: repS done (some true) ++
            some true :: repS t (some false) ++ none :: L) wr)
        (applyT_wR (b := some false) (xt := xt) (yt := yt)
          (repS (K + done) (some false) ++ none :: repS done (some true) ++
            some true :: repS t (some false) ++ none :: L) wr)
      obtain ⟨wr', hwr', hrest⟩ := ih K (done + 1) xt yt L wr.tail (blL_tail hwr)
      refine ⟨wr', hwr', ?_⟩
      have h678 : RunsIn (appendCopyProg b exit) b (b + 7) (1 + (K + done + 1))
          (wcfg (b + 3) xt yt
            (repS done (some true) ++ some true :: repS t (some false) ++ none :: L)
            none (repS (K + done) (some false) ++ none :: wr))
          (wcfg b xt yt
            (some false :: (repS (K + done) (some false) ++ none :: repS done (some true) ++
              some true :: repS t (some false) ++ none :: L))
            (hd wr) wr.tail) := by
        have h78 := RunsIn.trans_eq h7 (by simp [List.append_assoc]) h8
        exact RunsIn.trans_eq h6 (by simp [R4, List.append_assoc]) h78
      have hone := RunsIn.trans_eq h0 (by simp [W1, List.append_assoc])
        (RunsIn.trans_eq h1 (by simp [List.append_assoc])
          (RunsIn.trans_eq h2 (by simp [Rest, List.append_assoc])
            (RunsIn.trans_eq h3 (by simp [List.append_assoc])
              (RunsIn.trans_eq h4 (by simp [R3, List.append_assoc])
                (RunsIn.trans_eq h5 (by simp [List.append_assoc]) h678)))))
      have hstep : 1 + (K + done + (1 + (done + (1 + (done + (1 + (K + done + 1))))))) =
          appendCopyStepCost K done := by simp [appendCopyStepCost]; omega
      rw [hstep, blL_hd hwr] at hone
      have hnorm : RunsIn (appendCopyProg b exit) b (b + 7) (appendCopyStepCost K done)
          (wcfg b xt yt (repS (K + done) (some false) ++ none :: repS done (some true) ++
            repS (t + 1) (some false) ++ none :: L) none wr)
          (wcfg b xt yt (repS (K + (done + 1)) (some false) ++ none ::
            repS (done + 1) (some true) ++ repS t (some false) ++ none :: L) none wr.tail) := by
        have hs2 : repS done (some true) ++ [some true] = repS (done + 1) (some true) :=
          repS_append_single done (some true)
        have hs3 : some false :: repS (K + done) (some false) = repS (K + (done + 1)) (some false) := by
          rw [show K + (done + 1) = (K + done) + 1 by omega, repS_succ]
        rw [← hs3, ← hs2]
        simpa [W1, Rest, R3, R4, List.append_assoc] using hone
      have htotal := RunsIn.trans hnorm hrest
      have hsum : t + (done + 1) = t + 1 + done := by omega
      rw [hsum] at htotal
      exact htotal

theorem appendCopyProg_run (b exit K B : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ wr', blL wr' ∧
      RunsIn (appendCopyProg b exit) b (b + 7) (appendCopySteps B K 0)
        (wcfg b xt yt (repS K (some false) ++ none :: repS B (some false) ++ none :: L) none wr)
        (wcfg exit xt yt (repS (K + B) (some false) ++ none :: repS B (some false) ++ none :: L) none wr') := by
  simpa [repS_zero] using appendCopyLoop b exit B K 0 xt yt L wr hwr

-- ── 乘法子程式 `mulProg b`（佔用 `[b, b + 18)`，出口 `b + 18`）────────────

def mulPrefix (b : Nat) : Program :=
  [ mT b (b + 1) none Move.R none,
    mT (b + 1) (b + 2) none Move.L none,
    mT (b + 2) (b + 2) (some (some false)) Move.L none,
    mT (b + 2) (b + 3) (some none) Move.L none,
    mT (b + 3) (b + 3) (some (some false)) Move.L none,
    mT (b + 3) (b + 4) (some none) Move.L none,
    mT (b + 4) (b + 4) (some (some true)) Move.L none,
    mT (b + 4) (b + 5) (some (some false)) Move.R (some (some true)),
    mT (b + 4) (b + 15) (some none) Move.R none,
    mT (b + 5) (b + 5) (some (some true)) Move.R none,
    mT (b + 5) (b + 6) (some none) Move.R none,
    mT (b + 6) (b + 6) (some (some false)) Move.R none,
    mT (b + 6) (b + 7) (some none) Move.R none,
    mT (b + 7) (b + 7) (some (some false)) Move.R none,
    mT (b + 7) (b + 8) (some none) Move.N none ]

def mulSuffix (b : Nat) : Program :=
  [ mT (b + 15) (b + 15) (some (some true)) Move.R none,
    mT (b + 15) (b + 16) (some none) Move.R none,
    mT (b + 16) (b + 16) (some (some false)) Move.R none,
    mT (b + 16) (b + 17) (some none) Move.R none,
    mT (b + 17) (b + 17) (some (some false)) Move.R none,
    mT (b + 17) (b + 18) (some none) Move.N none ]

def mulProg (b : Nat) : Program :=
  mulPrefix b ++ appendCopyProg (b + 8) (b + 1) ++ mulSuffix b

theorem mulPrefix_q_range (b : Nat) : ∀ t ∈ mulPrefix b, b ≤ t.q ∧ t.q < b + 8 := by
  intro t ht
  simp only [mulPrefix, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem mulSuffix_q_range (b : Nat) : ∀ t ∈ mulSuffix b, b + 15 ≤ t.q ∧ t.q < b + 18 := by
  intro t ht
  simp only [mulSuffix, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem mulProg_q_range (b : Nat) : ∀ t ∈ mulProg b, b ≤ t.q ∧ t.q < b + 18 := by
  intro t ht
  simp only [mulProg, List.mem_append] at ht
  rcases ht with (h | h) | h
  · have := mulPrefix_q_range b t h; omega
  · have := appendCopyProg_q_range (b + 8) (b + 1) t h; omega
  · have := mulSuffix_q_range b t h; omega

private theorem mul_pre_fm {b : Nat} {c : Config} {tr : Trans}
    (h : firstMatch (mulPrefix b) c = some tr) :
    firstMatch (mulProg b) c = some tr := by
  rw [mulProg, List.append_assoc]
  exact firstMatch_append_left h

private theorem mul_suf_fm {b : Nat} {c : Config} {tr : Trans} (hq : b + 15 ≤ c.q)
    (h : firstMatch (mulSuffix b) c = some tr) :
    firstMatch (mulProg b) c = some tr := by
  rw [mulProg]
  refine (fm_skip ?_).trans h
  intro t ht hc
  rw [List.mem_append] at ht
  rcases ht with h1 | h2
  · have := mulPrefix_q_range b t h1; omega
  · have := appendCopyProg_q_range (b + 8) (b + 1) t h2; omega

private theorem mul_fm_0 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (mulProg b) (wcfg b xt yt wl c0 wr) = some (mT b (b + 1) none Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix; rw [firstMatch_pos _ _ _ (enT_any _ _)]

private theorem mul_fm_1 (b : Nat) (xt yt : Tape) (wl wr : List Sym) (c0 : Sym) :
    firstMatch (mulProg b) (wcfg (b + 1) xt yt wl c0 wr) = some (mT (b + 1) (b + 2) none Move.L none) := by
  apply mul_pre_fm; unfold mulPrefix
  rw [fm_step_ne]
  · rw [firstMatch_pos _ _ _ (enT_any _ _)]
  · simp only [mT_q, wcfg]; omega

private theorem mul_fm_2_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 2) xt yt wl (some false) wr) =
      some (mT (b + 2) (b + 2) (some (some false)) Move.L none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_2_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 2) xt yt wl none wr) =
      some (mT (b + 2) (b + 3) (some none) Move.L none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_3_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 3) xt yt wl (some false) wr) =
      some (mT (b + 3) (b + 3) (some (some false)) Move.L none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_3_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 3) xt yt wl none wr) =
      some (mT (b + 3) (b + 4) (some none) Move.L none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_4_true (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 4) xt yt wl (some true) wr) =
      some (mT (b + 4) (b + 4) (some (some true)) Move.L none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem mul_fm_4_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 4) xt yt wl (some false) wr) =
      some (mT (b + 4) (b + 5) (some (some false)) Move.R (some (some true))) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_no _ _), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_4_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 4) xt yt wl none wr) =
      some (mT (b + 4) (b + 15) (some none) Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_5_true (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 5) xt yt wl (some true) wr) =
      some (mT (b + 5) (b + 5) (some (some true)) Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem mul_fm_5_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 5) xt yt wl none wr) =
      some (mT (b + 5) (b + 6) (some none) Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_6_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 6) xt yt wl (some false) wr) =
      some (mT (b + 6) (b + 6) (some (some false)) Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_6_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 6) xt yt wl none wr) =
      some (mT (b + 6) (b + 7) (some none) Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_7_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 7) xt yt wl (some false) wr) =
      some (mT (b + 7) (b + 7) (some (some false)) Move.R none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_7_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 7) xt yt wl none wr) =
      some (mT (b + 7) (b + 8) (some none) Move.N none) := by
  apply mul_pre_fm; unfold mulPrefix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_15_true (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 15) xt yt wl (some true) wr) =
      some (mT (b + 15) (b + 15) (some (some true)) Move.R none) := by
  apply mul_suf_fm (by simp only [mT_q, wcfg]; omega); unfold mulSuffix
  rw [firstMatch_pos _ _ _ (enT_true _ _)]

private theorem mul_fm_15_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 15) xt yt wl none wr) =
      some (mT (b + 15) (b + 16) (some none) Move.R none) := by
  apply mul_suf_fm (by simp only [mT_q, wcfg]; omega); unfold mulSuffix
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_16_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 16) xt yt wl (some false) wr) =
      some (mT (b + 16) (b + 16) (some (some false)) Move.R none) := by
  apply mul_suf_fm (by simp only [mT_q, wcfg]; omega); unfold mulSuffix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_16_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 16) xt yt wl none wr) =
      some (mT (b + 16) (b + 17) (some none) Move.R none) := by
  apply mul_suf_fm (by simp only [mT_q, wcfg]; omega); unfold mulSuffix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem mul_fm_17_false (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 17) xt yt wl (some false) wr) =
      some (mT (b + 17) (b + 17) (some (some false)) Move.R none) := by
  apply mul_suf_fm (by simp only [mT_q, wcfg]; omega); unfold mulSuffix
  skip_ne
  rw [firstMatch_pos _ _ _ (enT_false _ _)]

private theorem mul_fm_17_none (b : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (mulProg b) (wcfg (b + 17) xt yt wl none wr) =
      some (mT (b + 17) (b + 18) (some none) Move.N none) := by
  apply mul_suf_fm (by simp only [mT_q, wcfg]; omega); unfold mulSuffix
  skip_ne
  rw [firstMatch_neg _ _ _ (enT_false_nil _ _), firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

def mulPreCost (K B d : Nat) : Nat := 2 * K + 2 * B + 2 * d + 7

def mulLoopSteps : Nat → Nat → Nat → Nat
  | 0, d, B => mulPreCost (d * B) B d
  | t + 1, d, B => mulPreCost (d * B) B d + appendCopySteps B (d * B) 0 + mulLoopSteps t (d + 1) B

def mulSteps (A B : Nat) : Nat := 1 + mulLoopSteps A 0 B

private theorem mulIter_pre (b t K B d : Nat) (xt yt : Tape) (L wr : List Sym) :
    let W := repS K (some false) ++ none :: repS B (some false) ++ none ::
      repS d (some true) ++ repS (t + 1) (some false) ++ none :: L
    RunsIn (mulProg b) b (b + 18) (mulPreCost K B d)
      (wcfg (b + 1) xt yt W none wr)
      (wcfg (b + 8) xt yt
        (repS K (some false) ++ none :: repS B (some false) ++ none ::
          repS (d + 1) (some true) ++ repS t (some false) ++ none :: L)
        none wr) := by
  intro W
  have h1 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_1 b xt yt W wr none) (applyT_L (xt := xt) (yt := yt) W wr)
  let Rest1 := repS B (some false) ++ none :: repS d (some true) ++ repS (t + 1) (some false) ++ none :: L
  have hdec1 : hd W :: W.tail = repS K (some false) ++ none :: Rest1 := by
    simpa [W, Rest1, List.append_assoc] using hd_cons_tail (l := W) (by simp [W])
  have h2 := sub_scanL_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 2) (by omega) (by omega) (mul_fm_2_false b)
    K xt yt W.tail (none :: wr) (hd W) none Rest1 hdec1
  have h3 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_2_none b xt yt Rest1 (repS K (some false) ++ none :: wr))
    (applyT_L (xt := xt) (yt := yt) Rest1 (repS K (some false) ++ none :: wr))
  let Rest2 := repS d (some true) ++ repS (t + 1) (some false) ++ none :: L
  have hdec2 : hd Rest1 :: Rest1.tail = repS B (some false) ++ none :: Rest2 := by
    simpa [Rest1, Rest2, List.append_assoc] using hd_cons_tail (l := Rest1) (by simp [Rest1])
  have h4 := sub_scanL_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 3) (by omega) (by omega) (mul_fm_3_false b)
    B xt yt Rest1.tail (none :: repS K (some false) ++ none :: wr) (hd Rest1) none Rest2 hdec2
  have h5 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_3_none b xt yt Rest2 (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
    (applyT_L (xt := xt) (yt := yt) Rest2 (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
  have hdec3 : hd Rest2 :: Rest2.tail =
      repS d (some true) ++ some false :: (repS t (some false) ++ none :: L) := by
    simpa [Rest2, repS_succ, List.cons_append, List.append_assoc] using
      hd_cons_tail (l := Rest2) (by simp [Rest2])
  have h6 := sub_scanL_rep_eq true (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 4) (by omega) (by omega) (mul_fm_4_true b)
    d xt yt Rest2.tail (none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr)
    (hd Rest2) (some false) (repS t (some false) ++ none :: L) hdec3
  have h7 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_4_false b xt yt (repS t (some false) ++ none :: L)
      (repS d (some true) ++ none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
    (applyT_wR (b := some true) (xt := xt) (yt := yt) (repS t (some false) ++ none :: L)
      (repS d (some true) ++ none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
  let R5 := repS d (some true) ++ none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr
  have hdec5 : hd R5 :: R5.tail = repS d (some true) ++ none ::
      (repS B (some false) ++ none :: repS K (some false) ++ none :: wr) := by
    simpa [R5, List.append_assoc] using hd_cons_tail (l := R5) (by simp [R5])
  have h8 := sub_scanR_rep_eq true (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 5) (by omega) (by omega) (mul_fm_5_true b)
    d xt yt (some true :: repS t (some false) ++ none :: L) R5.tail (hd R5) none
    (repS B (some false) ++ none :: repS K (some false) ++ none :: wr) hdec5
  let L6 := repS (d + 1) (some true) ++ repS t (some false) ++ none :: L
  have hs_d : repS d (some true) ++ (some true :: repS t (some false) ++ none :: L) = L6 := by
    simp [L6, repS_succ, ← repS_append_single d (some true), List.append_assoc]
  have h9 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_5_none b xt yt (repS d (some true) ++ some true :: repS t (some false) ++ none :: L)
      (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
    (applyT_R (xt := xt) (yt := yt) (repS d (some true) ++ some true :: repS t (some false) ++ none :: L)
      (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
  let R6 := repS B (some false) ++ none :: repS K (some false) ++ none :: wr
  have hdec6 : hd R6 :: R6.tail = repS B (some false) ++ none :: (repS K (some false) ++ none :: wr) := by
    simpa [R6, List.append_assoc] using hd_cons_tail (l := R6) (by simp [R6])
  have h10 := sub_scanR_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 6) (by omega) (by omega) (mul_fm_6_false b)
    B xt yt (none :: L6) R6.tail (hd R6) none (repS K (some false) ++ none :: wr) hdec6
  have h11 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_6_none b xt yt (repS B (some false) ++ none :: L6) (repS K (some false) ++ none :: wr))
    (applyT_R (xt := xt) (yt := yt) (repS B (some false) ++ none :: L6) (repS K (some false) ++ none :: wr))
  let R7 := repS K (some false) ++ none :: wr
  have hdec7 : hd R7 :: R7.tail = repS K (some false) ++ none :: wr := hd_cons_tail (by simp [R7])
  have h12 := sub_scanR_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 7) (by omega) (by omega) (mul_fm_7_false b)
    K xt yt (none :: repS B (some false) ++ none :: L6) R7.tail (hd R7) none wr hdec7
  have h13 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_7_none b xt yt (repS K (some false) ++ none :: repS B (some false) ++ none :: L6) wr)
    (applyT_N (xt := xt) (yt := yt) (repS K (some false) ++ none :: repS B (some false) ++ none :: L6) wr)
  have h1213 := RunsIn.trans_eq h12 (by simp [List.append_assoc]) h13
  have h111213 := RunsIn.trans_eq h11 (by simp [R7, List.append_assoc]) h1213
  have h10_13 := RunsIn.trans_eq h10 (by simp [List.append_assoc]) h111213
  have h9_13 := RunsIn.trans_eq h9
    (by simp [L6, R6, repS_succ, ← repS_append_single d (some true), List.append_assoc]) h10_13
  have hjoin := RunsIn.trans_eq h1 (by simp [W, Rest1, List.append_assoc])
    (RunsIn.trans_eq h2 (by simp [List.append_assoc])
      (RunsIn.trans_eq h3 (by simp [Rest1, Rest2, List.append_assoc])
        (RunsIn.trans_eq h4 (by simp [List.append_assoc])
          (RunsIn.trans_eq h5 (by simp [Rest2, List.append_assoc])
            (RunsIn.trans_eq h6 (by simp [List.append_assoc])
              (RunsIn.trans_eq h7 (by simp [R5, List.append_assoc])
                (RunsIn.trans_eq h8 (by simp [List.append_assoc]) h9_13)))))))
  have hstep : 1 + (K + (1 + (B + (1 + (d + (1 + (d + (1 + (B + (1 + (K + 1))))))))))) =
      mulPreCost K B d := by simp [mulPreCost]; omega
  rw [hstep] at hjoin
  exact RunsIn.cast (by simp [W, List.append_assoc]) (by simp [L6, List.append_assoc]) hjoin

private theorem mulIter_exit (b K B d : Nat) (xt yt : Tape) (L wr : List Sym) :
    let W := repS K (some false) ++ none :: repS B (some false) ++ none ::
      repS d (some true) ++ none :: L
    RunsIn (mulProg b) b (b + 18) (mulPreCost K B d)
      (wcfg (b + 1) xt yt W none wr)
      (wcfg (b + 18) xt yt W none wr) := by
  intro W
  have h1 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_1 b xt yt W wr none) (applyT_L (xt := xt) (yt := yt) W wr)
  let Rest1 := repS B (some false) ++ none :: repS d (some true) ++ none :: L
  have hdec1 : hd W :: W.tail = repS K (some false) ++ none :: Rest1 := by
    simpa [W, Rest1, List.append_assoc] using hd_cons_tail (l := W) (by simp [W])
  have h2 := sub_scanL_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 2) (by omega) (by omega) (mul_fm_2_false b)
    K xt yt W.tail (none :: wr) (hd W) none Rest1 hdec1
  have h3 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_2_none b xt yt Rest1 (repS K (some false) ++ none :: wr))
    (applyT_L (xt := xt) (yt := yt) Rest1 (repS K (some false) ++ none :: wr))
  let Rest2 := repS d (some true) ++ none :: L
  have hdec2 : hd Rest1 :: Rest1.tail = repS B (some false) ++ none :: Rest2 := by
    simpa [Rest1, Rest2, List.append_assoc] using hd_cons_tail (l := Rest1) (by simp [Rest1])
  have h4 := sub_scanL_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 3) (by omega) (by omega) (mul_fm_3_false b)
    B xt yt Rest1.tail (none :: repS K (some false) ++ none :: wr) (hd Rest1) none Rest2 hdec2
  have h5 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_3_none b xt yt Rest2 (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
    (applyT_L (xt := xt) (yt := yt) Rest2 (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
  have hdec3 : hd Rest2 :: Rest2.tail = repS d (some true) ++ none :: L := hd_cons_tail (by simp [Rest2])
  have h6 := sub_scanL_rep_eq true (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 4) (by omega) (by omega) (mul_fm_4_true b)
    d xt yt Rest2.tail (none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr)
    (hd Rest2) none L hdec3
  have h7 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_4_none b xt yt L (repS d (some true) ++ none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
    (applyT_R (xt := xt) (yt := yt) L (repS d (some true) ++ none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
  let R15 := repS d (some true) ++ none :: repS B (some false) ++ none :: repS K (some false) ++ none :: wr
  have hdec15 : hd R15 :: R15.tail = repS d (some true) ++ none ::
      (repS B (some false) ++ none :: repS K (some false) ++ none :: wr) := by
    simpa [R15, List.append_assoc] using hd_cons_tail (l := R15) (by simp [R15])
  have h8 := sub_scanR_rep_eq true (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 15) (by omega) (by omega) (mul_fm_15_true b)
    d xt yt (none :: L) R15.tail (hd R15) none
    (repS B (some false) ++ none :: repS K (some false) ++ none :: wr) hdec15
  have h9 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_15_none b xt yt (repS d (some true) ++ none :: L)
      (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
    (applyT_R (xt := xt) (yt := yt) (repS d (some true) ++ none :: L)
      (repS B (some false) ++ none :: repS K (some false) ++ none :: wr))
  let R16 := repS B (some false) ++ none :: repS K (some false) ++ none :: wr
  have hdec16 : hd R16 :: R16.tail = repS B (some false) ++ none :: (repS K (some false) ++ none :: wr) := by
    simpa [R16, List.append_assoc] using hd_cons_tail (l := R16) (by simp [R16])
  have h10 := sub_scanR_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 16) (by omega) (by omega) (mul_fm_16_false b)
    B xt yt (none :: repS d (some true) ++ none :: L) R16.tail (hd R16) none
    (repS K (some false) ++ none :: wr) hdec16
  have h11 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_16_none b xt yt (repS B (some false) ++ none :: repS d (some true) ++ none :: L)
      (repS K (some false) ++ none :: wr))
    (applyT_R (xt := xt) (yt := yt) (repS B (some false) ++ none :: repS d (some true) ++ none :: L)
      (repS K (some false) ++ none :: wr))
  let R17 := repS K (some false) ++ none :: wr
  have hdec17 : hd R17 :: R17.tail = repS K (some false) ++ none :: wr := hd_cons_tail (by simp [R17])
  have h12 := sub_scanR_rep_eq false (sub := mulProg b) (lo := b) (hi := b + 18)
    (s := b + 17) (by omega) (by omega) (mul_fm_17_false b)
    K xt yt (none :: repS B (some false) ++ none :: repS d (some true) ++ none :: L)
    R17.tail (hd R17) none wr hdec17
  have h13 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_17_none b xt yt (repS K (some false) ++ none :: repS B (some false) ++ none ::
      repS d (some true) ++ none :: L) wr)
    (applyT_N (xt := xt) (yt := yt) (repS K (some false) ++ none :: repS B (some false) ++ none ::
      repS d (some true) ++ none :: L) wr)
  have h1213 := RunsIn.trans_eq h12 (by simp [List.append_assoc]) h13
  have h111213 := RunsIn.trans_eq h11 (by simp [R17, List.append_assoc]) h1213
  have h10_13 := RunsIn.trans_eq h10 (by simp [List.append_assoc]) h111213
  have h9_13 := RunsIn.trans_eq h9 (by simp [R16, List.append_assoc]) h10_13
  have hjoin := RunsIn.trans_eq h1 (by simp [W, Rest1, List.append_assoc])
    (RunsIn.trans_eq h2 (by simp [List.append_assoc])
      (RunsIn.trans_eq h3 (by simp [Rest1, Rest2, List.append_assoc])
        (RunsIn.trans_eq h4 (by simp [List.append_assoc])
          (RunsIn.trans_eq h5 (by simp [Rest2, List.append_assoc])
            (RunsIn.trans_eq h6 (by simp [List.append_assoc])
              (RunsIn.trans_eq h7 (by simp [R15, List.append_assoc])
                (RunsIn.trans_eq h8 (by simp [List.append_assoc]) h9_13)))))))
  have hstep : 1 + (K + (1 + (B + (1 + (d + (1 + (d + (1 + (B + (1 + (K + 1))))))))))) =
      mulPreCost K B d := by simp [mulPreCost]; omega
  rw [hstep] at hjoin
  simpa [W, Rest1, Rest2, R15, R16, R17, List.append_assoc] using hjoin

private theorem mulLoop_run (b : Nat) :
    ∀ (todo done B : Nat) (xt yt : Tape) (L wr : List Sym), blL wr →
      ∃ wr', blL wr' ∧
        RunsIn (mulProg b) b (b + 18) (mulLoopSteps todo done B)
          (wcfg (b + 1) xt yt
            (repS (done * B) (some false) ++ none :: repS B (some false) ++ none ::
              repS done (some true) ++ repS todo (some false) ++ none :: L) none wr)
          (wcfg (b + 18) xt yt
            (repS ((todo + done) * B) (some false) ++ none :: repS B (some false) ++ none ::
              repS (todo + done) (some true) ++ none :: L) none wr') := by
  intro todo
  induction todo with
  | zero =>
      intro done B xt yt L wr hwr
      refine ⟨wr, hwr, ?_⟩
      simpa [repS_zero, List.nil_append, mulLoopSteps] using
        mulIter_exit b (done * B) B done xt yt L wr
  | succ t ih =>
      intro done B xt yt L wr hwr
      have hpre := mulIter_pre b t (done * B) B done xt yt L wr
      obtain ⟨wr1, hwr1, hac_raw⟩ := appendCopyProg_run (b + 8) (b + 1) (done * B) B xt yt
        (repS (done + 1) (some true) ++ repS t (some false) ++ none :: L) wr hwr
      have hac : RunsIn (mulProg b) b (b + 18) (appendCopySteps B (done * B) 0) _ _ :=
        RunsIn.embed (p1 := mulPrefix b) (sub := appendCopyProg (b + 8) (b + 1)) (p2 := mulSuffix b)
          rfl (fun u hu => (mulPrefix_q_range b u hu).2) (by omega) (by omega) hac_raw
      have hcomb : RunsIn (mulProg b) b (b + 18) (mulPreCost (done * B) B done + appendCopySteps B (done * B) 0)
          (wcfg (b + 1) xt yt
            (repS (done * B) (some false) ++ none :: repS B (some false) ++ none ::
              repS done (some true) ++ repS (t + 1) (some false) ++ none :: L) none wr)
          (wcfg (b + 1) xt yt
            (repS ((done + 1) * B) (some false) ++ none :: repS B (some false) ++ none ::
              repS (done + 1) (some true) ++ repS t (some false) ++ none :: L) none wr1) := by
        have hmul : done * B + B = (done + 1) * B := by rw [Nat.succ_mul]
        have hraw := RunsIn.trans_eq hpre (by simp [List.append_assoc]) hac
        exact RunsIn.cast (by simp [List.append_assoc]) (by rw [← hmul]; simp [List.append_assoc]) hraw
      obtain ⟨wr2, hwr2, hrest⟩ := ih (done + 1) B xt yt L wr1 hwr1
      refine ⟨wr2, hwr2, ?_⟩
      have htotal := RunsIn.trans hcomb hrest
      have hsum : t + (done + 1) = t + 1 + done := by omega
      rw [hsum] at htotal
      simpa [mulLoopSteps, Nat.add_assoc] using htotal

theorem mulProg_run (b A B : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ wr', blL wr' ∧
      RunsIn (mulProg b) b (b + 18) (mulSteps A B)
        (wcfg b xt yt (repS B (some false) ++ none :: repS A (some false) ++ none :: L) none wr)
        (wcfg (b + 18) xt yt
          (repS (A * B) (some false) ++ none :: repS B (some false) ++ none ::
            repS A (some true) ++ none :: L) none wr') := by
  let W0 := repS B (some false) ++ none :: repS A (some false) ++ none :: L
  have h0 := RunsIn.singleW (sub := mulProg b) (lo := b) (hi := b + 18) (by omega) (by omega)
    (mul_fm_0 b xt yt W0 wr none) (applyT_R (xt := xt) (yt := yt) W0 wr)
  obtain ⟨wr', hwr', hloop⟩ := mulLoop_run b A 0 B xt yt L wr.tail (blL_tail hwr)
  refine ⟨wr', hwr', ?_⟩
  rw [blL_hd hwr] at h0
  simp only [Nat.zero_mul, repS_zero, Nat.add_zero] at hloop
  have htotal := RunsIn.trans_eq h0 (by simp [W0, List.append_assoc]) hloop
  exact RunsIn.cast (by simp [W0, List.append_assoc]) (by simp [List.append_assoc]) htotal

theorem appendCopySteps_mono_K {t K₁ K₂ d : Nat} (h : K₁ ≤ K₂) :
    appendCopySteps t K₁ d ≤ appendCopySteps t K₂ d := by
  induction t generalizing d with
  | zero => simp [appendCopySteps, appendCopyStepCost]; omega
  | succ k ih =>
      simp only [appendCopySteps]
      have ha : appendCopyStepCost K₁ d ≤ appendCopyStepCost K₂ d := by
        simp [appendCopyStepCost]; omega
      exact Nat.add_le_add ha (ih (d := d + 1))

theorem mulSteps_le (A B : Nat) :
    mulSteps A B ≤ 1 + (A + 1) * (2 * A * B + 2 * B + 2 * A + 7 + (B + 1) * (2 * A * B + 4 * B + 5)) := by
  have hloop : ∀ (t d : Nat), t + d = A →
      mulLoopSteps t d B ≤ (t + 1) * (2 * A * B + 2 * B + 2 * A + 7 + (B + 1) * (2 * A * B + 4 * B + 5)) := by
    intro t
    induction t with
    | zero =>
        intro d hd
        simp only [mulLoopSteps, mulPreCost, Nat.zero_add, Nat.one_mul]
        rw [Nat.zero_add] at hd
        subst hd
        rw [Nat.mul_assoc 2 d B]
        omega
    | succ k ih =>
        intro d hd
        have hih := ih (d + 1) (by omega)
        have hdle : d ≤ A := by omega
        have hKB : d * B ≤ A * B := Nat.mul_le_mul_right B hdle
        have h2KB : 2 * (d * B) ≤ 2 * A * B := by
          rw [Nat.mul_assoc 2 A B]
          exact Nat.mul_le_mul_left 2 hKB
        have hpre : mulPreCost (d * B) B d ≤ 2 * A * B + 2 * B + 2 * A + 7 := by
          simp only [mulPreCost]
          omega
        have hac : appendCopySteps B (d * B) 0 ≤ (B + 1) * (2 * A * B + 4 * B + 5) := by
          have h1 := appendCopySteps_mono_K (t := B) (d := 0) hKB
          have h2 := appendCopySteps_le B (A * B) 0
          rw [Nat.add_zero, ← Nat.mul_assoc 2 A B] at h2
          exact Nat.le_trans h1 h2
        let U := 2 * A * B + 2 * B + 2 * A + 7 + (B + 1) * (2 * A * B + 4 * B + 5)
        have hbody : mulPreCost (d * B) B d + appendCopySteps B (d * B) 0 ≤ U := by
          simp only [U]; omega
        rw [mulLoopSteps]
        have hmul_eq : U + (k + 1) * U = (k + 2) * U := by
          rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul (k + 1) 1, Nat.one_mul, Nat.add_comm]
        exact Nat.le_trans (Nat.add_le_add hbody hih) (Nat.le_of_eq hmul_eq)
  simpa [mulSteps] using Nat.succ_le_succ (hloop A 0 (by omega))

-- ────────────── 8.6.5 階段 4 後半：平方與多輪平方 ──────────────

def sqRoundProg (b : Nat) : Program :=
  [mT b (b + 1) none Move.R none] ++
  appendCopyProg (b + 1) (b + 8) ++
  mulProg (b + 8)

theorem sqRoundProg_q_range (b : Nat) :
    ∀ t ∈ sqRoundProg b, b ≤ t.q ∧ t.q < b + 26 := by
  intro t ht
  simp only [sqRoundProg, List.mem_append, List.mem_singleton] at ht
  rcases ht with (rfl | h) | h
  · simp [mT_q]
  · have := appendCopyProg_q_range (b + 1) (b + 8) t h; omega
  · have := mulProg_q_range (b + 8) t h; omega

def sqRoundSteps (M : Nat) : Nat :=
  1 + appendCopySteps M 0 0 + mulSteps M M

theorem sqRoundSteps_le (M : Nat) :
    sqRoundSteps M ≤ 64 * (M + 1) ^ 4 := by
  let N := M + 1
  have hN1 : 1 ≤ N := Nat.succ_pos M
  have hMN : M ≤ N := Nat.le_succ M
  have h1N2 : 1 ≤ N * N := Nat.mul_pos hN1 hN1
  have hMN2 : M * M ≤ N * N := Nat.mul_le_mul hMN hMN
  have hNN2 : N ≤ N * N := Nat.le_mul_of_pos_right N hN1
  have hac_raw := appendCopySteps_le M 0 0
  have hac_lin : 2 * 0 + 4 * (M + 0) + 5 ≤ 5 * N := by simp [N]; omega
  have hac_n2 : appendCopySteps M 0 0 ≤ 5 * (N * N) := by
    have h := Nat.le_trans hac_raw (Nat.mul_le_mul_left N hac_lin)
    simpa [N, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hN2_N4 : N * N ≤ N ^ 4 := by
    rw [show N ^ 4 = (N * N) * (N * N) by simp [Nat.pow_succ, Nat.mul_assoc]]
    exact Nat.le_mul_of_pos_right (N * N) h1N2
  have hac_n4 : appendCopySteps M 0 0 ≤ 5 * N ^ 4 :=
    Nat.le_trans hac_n2 (Nat.mul_le_mul_left 5 hN2_N4)
  have hmul_raw := mulSteps_le M M
  have hm_inner : 2 * M * M + 4 * M + 5 ≤ 11 * (N * N) := by
    rw [Nat.mul_assoc 2 M M]
    calc 2 * (M * M) + 4 * M + 5 ≤ 2 * (N * N) + 4 * N + 5 * 1 := by omega
      _ ≤ 2 * (N * N) + 4 * (N * N) + 5 * (N * N) := by
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hNN2) _)
            (Nat.mul_le_mul_left 5 h1N2)
      _ = 11 * (N * N) := by omega
  have hm_mid : (M + 1) * (2 * M * M + 4 * M + 5) ≤ 11 * N ^ 3 := by
    have h := Nat.mul_le_mul_left N hm_inner
    rw [show N ^ 3 = N * (N * N) by simp [Nat.pow_succ, Nat.mul_assoc]]
    simpa [N, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hm_n3 : 2 * M * M + 2 * M + 2 * M + 7 ≤ 13 * (N * N) := by
    rw [Nat.mul_assoc 2 M M]
    calc 2 * (M * M) + 2 * M + 2 * M + 7 ≤ 2 * (N * N) + 4 * N + 7 * 1 := by omega
      _ ≤ 2 * (N * N) + 4 * (N * N) + 7 * (N * N) := by
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hNN2) _)
            (Nat.mul_le_mul_left 7 h1N2)
      _ = 13 * (N * N) := by omega
  have hm_n3' : 13 * (N * N) ≤ 13 * N ^ 3 := by
    apply Nat.mul_le_mul_left 13
    rw [show N ^ 3 = (N * N) * N by simp [Nat.pow_succ]]
    exact Nat.le_mul_of_pos_right (N * N) hN1
  have hm_body : 2 * M * M + 2 * M + 2 * M + 7 + (M + 1) * (2 * M * M + 4 * M + 5) ≤ 24 * N ^ 3 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_trans hm_n3 hm_n3') hm_mid) (by omega)
  have hm_mul : (M + 1) * (2 * M * M + 2 * M + 2 * M + 7 + (M + 1) * (2 * M * M + 4 * M + 5)) ≤ 24 * N ^ 4 := by
    have h := Nat.mul_le_mul_left N hm_body
    rw [show N ^ 4 = N * N ^ 3 by simp [Nat.pow_succ, Nat.mul_comm]]
    simpa [N, Nat.mul_left_comm, Nat.mul_assoc] using h
  have h1N4 : 1 ≤ N ^ 4 := Nat.le_trans h1N2 hN2_N4
  have hm_n4 : mulSteps M M ≤ 25 * N ^ 4 := by
    exact Nat.le_trans hmul_raw (by omega)
  change 1 + appendCopySteps M 0 0 + mulSteps M M ≤ 64 * N ^ 4
  omega

theorem sqRoundProg_run (b M : Nat) (xt yt : Tape) (L wr : List Sym) (hwr : blL wr) :
    ∃ wr', blL wr' ∧
      RunsIn (sqRoundProg b) b (b + 26) (sqRoundSteps M)
        (wcfg b xt yt (repS M (some false) ++ none :: L) none wr)
        (wcfg (b + 26) xt yt
          (repS (M * M) (some false) ++ none :: repS M (some false) ++ none ::
            repS M (some true) ++ none :: L) none wr') := by
  have hfm0 : firstMatch (sqRoundProg b) (wcfg b xt yt (repS M (some false) ++ none :: L) none wr) =
      some (mT b (b + 1) none Move.R none) := by
    simp [sqRoundProg, firstMatch, enabled, optMatch, mT, wcfg]
  have h0 := RunsIn.singleW (sub := sqRoundProg b) (lo := b) (hi := b + 26) (by omega) (by omega)
    hfm0 (applyT_R (xt := xt) (yt := yt) (repS M (some false) ++ none :: L) wr)
  rw [blL_hd hwr] at h0
  obtain ⟨wr1, hwr1, hac_raw⟩ :=
    appendCopyProg_run (b + 1) (b + 8) 0 M xt yt L wr.tail (blL_tail hwr)
  have h1 : RunsIn (sqRoundProg b) b (b + 26) (appendCopySteps M 0 0) _ _ :=
    RunsIn.embed (p1 := [mT b (b + 1) none Move.R none])
      (sub := appendCopyProg (b + 1) (b + 8)) (p2 := mulProg (b + 8))
      (lo := b + 1) (hi := b + 8) (lo' := b) (hi' := b + 26)
      (by simp [sqRoundProg])
      (fun u hu => by simp at hu; subst hu; simp [mT_q])
      (by omega) (by omega) hac_raw
  obtain ⟨wr2, hwr2, hmul_raw⟩ := mulProg_run (b + 8) M M xt yt L wr1 hwr1
  have h2 : RunsIn (sqRoundProg b) b (b + 26) (mulSteps M M) _ _ :=
    RunsIn.embed (p1 := [mT b (b + 1) none Move.R none] ++ appendCopyProg (b + 1) (b + 8))
      (sub := mulProg (b + 8)) (p2 := [])
      (lo := b + 8) (hi := b + 26) (lo' := b) (hi' := b + 26)
      (by simp [sqRoundProg, List.append_assoc])
      (fun u hu => by
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with rfl | hmem
        · simp [mT_q]
        · have := appendCopyProg_q_range (b + 1) (b + 8) u hmem; omega)
      (by omega) (by omega) hmul_raw
  refine ⟨wr2, hwr2, ?_⟩
  have hjoin := RunsIn.trans_eq h0 (by simp [repS_zero, List.append_assoc])
    (RunsIn.trans_eq h1 (by simp [List.append_assoc]) h2)
  simpa [sqRoundSteps, Nat.add_assoc, List.append_assoc] using hjoin

def sqRoundsProg (b : Nat) : Nat → Program
  | 0 => []
  | r + 1 => sqRoundProg b ++ sqRoundsProg (b + 26) r

theorem sqRoundsProg_q_range (b r : Nat) :
    ∀ t ∈ sqRoundsProg b r, b ≤ t.q ∧ t.q < b + 26 * r := by
  induction r generalizing b with
  | zero => intro t ht; simp [sqRoundsProg] at ht
  | succ k ih =>
      intro t ht
      simp only [sqRoundsProg, List.mem_append] at ht
      rcases ht with h | h
      · have := sqRoundProg_q_range b t h; omega
      · have := ih (b + 26) t h; omega

inductive IsSegs : Nat → List Sym → List Sym → Prop
  | base (L_base : List Sym) (hnb : nbL L_base) : IsSegs 0 L_base L_base
  | push {G : Nat} {L_base top rest : List Sym} (htop : nbL top) :
      IsSegs G L_base rest → IsSegs (G + 1) L_base (top ++ none :: rest)

private theorem two_pow_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem one_le_pow_nat {a : Nat} (ha : 1 ≤ a) (m : Nat) : 1 ≤ a ^ m := by
  induction m with
  | zero => simp
  | succ j ihj => rw [Nat.pow_succ]; exact Nat.mul_pos ihj ha

private theorem le_pow_pos {a e : Nat} (ha : 1 ≤ a) (he : 1 ≤ e) : a ≤ a ^ e := by
  cases e with
  | zero => omega
  | succ m =>
      rw [Nat.pow_succ]
      exact Nat.le_mul_of_pos_left a (one_le_pow_nat ha m)

theorem sqRoundsProg_run (b : Nat) :
    ∀ (r M : Nat), 1 ≤ M → ∀ (xt yt : Tape) (L_base L wr : List Sym) (G : Nat),
      IsSegs G L_base L → blL wr →
      ∃ steps L' wr',
        blL wr' ∧
        IsSegs (G + 2 * r) L_base L' ∧
        RunsIn (sqRoundsProg b r) b (b + 26 * r) steps
          (wcfg b xt yt (repS M (some false) ++ none :: L ++ [none]) none wr)
          (wcfg (b + 26 * r) xt yt (repS (M ^ (2 ^ r)) (some false) ++ none :: L' ++ [none]) none wr') ∧
        steps ≤ r * (64 * (M ^ (2 ^ r) + 1) ^ 4) ∧
        L'.length ≤ L.length + r * (2 * M ^ (2 ^ r) + 2) := by
  intro r
  induction r generalizing b with
  | zero =>
      intro M _ xt yt L_base L wr G hseg hwr
      refine ⟨0, L, wr, hwr, by simpa using hseg, ?_, by simp, by simp⟩
      simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_zero, Nat.add_zero]
      exact RunsIn.zero (wcfg b xt yt (repS M (some false) ++ none :: L ++ [none]) none wr)
  | succ k ih =>
      intro M hM xt yt L_base L wr G hseg hwr
      obtain ⟨wr1, hwr1, hround_raw⟩ := sqRoundProg_run b M xt yt (L ++ [none]) wr hwr
      have hround : RunsIn (sqRoundsProg b (k + 1)) b (b + 26 * (k + 1)) (sqRoundSteps M)
          (wcfg b xt yt (repS M (some false) ++ none :: L ++ [none]) none wr)
          (wcfg (b + 26) xt yt
            (repS (M * M) (some false) ++ none ::
              (repS M (some false) ++ none :: repS M (some true) ++ none :: L) ++ [none])
            none wr1) := by
        have hem := RunsIn.embed (full := sqRoundsProg b (k + 1))
          (p1 := []) (sub := sqRoundProg b) (p2 := sqRoundsProg (b + 26) k)
          (lo := b) (hi := b + 26) (lo' := b) (hi' := b + 26 * (k + 1))
          (by simp [sqRoundsProg]) (fun _ hu => by simp at hu) (by omega) (by omega) hround_raw
        exact RunsIn.cast (by simp [List.append_assoc]) (by simp [List.append_assoc]) hem
      let L1 := repS M (some false) ++ none :: repS M (some true) ++ none :: L
      have hseg1 : IsSegs (G + 2) L_base L1 := by
        have ht1 : nbL (repS M (some true)) := nbL_repS (by simp)
        have ht2 : nbL (repS M (some false)) := nbL_repS (by simp)
        simpa [L1, List.append_assoc] using IsSegs.push ht2 (IsSegs.push ht1 hseg)
      have hM1 : 1 ≤ M * M := Nat.mul_pos hM hM
      obtain ⟨steps2, L', wr2, hwr2, hseg2, hrest_raw, hsteps2, hlen2⟩ :=
        ih (b + 26) (M * M) hM1 xt yt L_base L1 wr1 (G + 2) hseg1 hwr1
      have hexp : (M * M) ^ (2 ^ k) = M ^ (2 ^ (k + 1)) := by
        rw [← Nat.pow_two M, ← Nat.pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by
          rw [Nat.pow_succ, Nat.mul_comm]]
      have hrest : RunsIn (sqRoundsProg b (k + 1)) b (b + 26 * (k + 1)) steps2
          (wcfg (b + 26) xt yt (repS (M * M) (some false) ++ none :: L1 ++ [none]) none wr1)
          (wcfg (b + 26 * (k + 1)) xt yt
            (repS (M ^ (2 ^ (k + 1))) (some false) ++ none :: L' ++ [none]) none wr2) := by
        have hem := RunsIn.embed (full := sqRoundsProg b (k + 1))
          (p1 := sqRoundProg b) (sub := sqRoundsProg (b + 26) k) (p2 := [])
          (lo := b + 26) (hi := b + 26 + 26 * k) (lo' := b) (hi' := b + 26 * (k + 1))
          (by simp [sqRoundsProg])
          (fun u hu => (sqRoundProg_q_range b u hu).2) (by omega) (by omega) hrest_raw
        have hqeq : b + 26 + 26 * k = b + 26 * (k + 1) := by omega
        rw [hexp, hqeq] at hem
        exact hem
      have hM_le_exp : M ≤ M ^ (2 ^ (k + 1)) :=
        le_pow_pos hM (two_pow_pos (k + 1))
      have hstep1 : sqRoundSteps M ≤ 64 * (M ^ (2 ^ (k + 1)) + 1) ^ 4 := by
        have h1 := sqRoundSteps_le M
        have h2 : (M + 1) ^ 4 ≤ (M ^ (2 ^ (k + 1)) + 1) ^ 4 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hM_le_exp 1) 4
        exact Nat.le_trans h1 (Nat.mul_le_mul_left 64 h2)
      have htotal_steps : sqRoundSteps M + steps2 ≤ (k + 1) * (64 * (M ^ (2 ^ (k + 1)) + 1) ^ 4) := by
        rw [hexp] at hsteps2
        let U := 64 * (M ^ (2 ^ (k + 1)) + 1) ^ 4
        have hm_eq : U + k * U = (k + 1) * U := by
          rw [show k + 1 = 1 + k by omega, Nat.add_mul 1 k U, Nat.one_mul]
        exact Nat.le_trans (Nat.add_le_add hstep1 hsteps2) (Nat.le_of_eq hm_eq)
      have htotal_len : L'.length ≤ L.length + (k + 1) * (2 * M ^ (2 ^ (k + 1)) + 2) := by
        rw [hexp] at hlen2
        have hL1_len : L1.length = L.length + (2 * M + 2) := by
          simp [L1, repS_length]; omega
        have hL1_ub : 2 * M + 2 ≤ 2 * M ^ (2 ^ (k + 1)) + 2 := by omega
        let V := 2 * M ^ (2 ^ (k + 1)) + 2
        have hm_eq : V + k * V = (k + 1) * V := by
          rw [show k + 1 = 1 + k by omega, Nat.add_mul 1 k V, Nat.one_mul]
        calc L'.length ≤ L1.length + k * V := hlen2
          _ = L.length + ((2 * M + 2) + k * V) := by omega
          _ ≤ L.length + (V + k * V) := Nat.add_le_add_left (Nat.add_le_add_right hL1_ub _) _
          _ = L.length + (k + 1) * V := by rw [hm_eq]
      have hseg_eq : IsSegs (G + 2 * (k + 1)) L_base L' := by
        rw [show G + 2 * (k + 1) = G + 2 + 2 * k by omega]
        exact hseg2
      refine ⟨sqRoundSteps M + steps2, L', wr2, hwr2, hseg_eq,
        RunsIn.trans_eq hround (by simp [L1, List.append_assoc]) hrest, htotal_steps, htotal_len⟩

-- ─────────────────── 8.7 階段 5：左掃縫合並讀出 `packQF` ───────────────────

private theorem nbL_eq_map_some : ∀ {A : List Sym}, nbL A →
    ∃ bs : List Bool, A = List.map some bs ∧ bs.length = A.length
  | [], _ => ⟨[], rfl, rfl⟩
  | none :: _, h => absurd rfl (h none (List.mem_cons_self ..))
  | some b :: r, h => by
      obtain ⟨bs, h1, h2⟩ := nbL_eq_map_some (nbL_tail h)
      exact ⟨b :: bs, by simp [h1], by simp [h2]⟩

private theorem IsSegs.length_le {g : Nat} {L_base S : List Sym} (h : IsSegs g L_base S) :
    L_base.length ≤ S.length := by
  induction h with
  | base _ _ => exact Nat.le_refl _
  | push _ _ ih => simp only [List.length_append, List.length_cons]; omega

def stitchLayer (s next : Nat) : Program :=
  [ mT s s (some (some true)) Move.L none,
    mT s s (some (some false)) Move.L none,
    mT s next (some none) Move.L (some (some true)) ]

def stitchLayers : Nat → Nat → Program
  | _, 0 => []
  | s, g + 1 => stitchLayer s (s + 1) ++ stitchLayers (s + 1) g

def stitchEnd (s qQ : Nat) : Program :=
  [ mT s s (some (some true)) Move.L none,
    mT s s (some (some false)) Move.L none,
    mT s qQ (some none) Move.R none ]

def stitchTail (s g qQ : Nat) : Program :=
  stitchLayers s g ++ stitchEnd (s + g) qQ

def stitchBackProg (b G qQ : Nat) : Program :=
  [mT b (b + 1) none Move.L none] ++ stitchTail (b + 1) G qQ

private theorem stitchLayer_q_range (s next : Nat) :
    ∀ t ∈ stitchLayer s next, t.q = s := by
  intro t ht
  simp only [stitchLayer, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp [mT_q]

private theorem stitchLayers_q_range (s g : Nat) :
    ∀ t ∈ stitchLayers s g, s ≤ t.q ∧ t.q < s + g := by
  induction g generalizing s with
  | zero => intro t ht; simp [stitchLayers] at ht
  | succ k ih =>
      intro t ht
      simp only [stitchLayers, List.mem_append] at ht
      rcases ht with h | h
      · have := stitchLayer_q_range s (s + 1) t h; omega
      · have := ih (s + 1) t h; omega

theorem stitchTail_q_range (s g qQ : Nat) :
    ∀ t ∈ stitchTail s g qQ, s ≤ t.q ∧ t.q < s + g + 1 := by
  intro t ht
  simp only [stitchTail, List.mem_append] at ht
  rcases ht with h | h
  · have := stitchLayers_q_range s g t h; omega
  · simp only [stitchEnd, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [mT_q] <;> omega

theorem stitchBackProg_q_range (b G qQ : Nat) :
    ∀ t ∈ stitchBackProg b G qQ, b ≤ t.q ∧ t.q < b + G + 2 := by
  intro t ht
  simp only [stitchBackProg, List.mem_append, List.mem_singleton] at ht
  rcases ht with rfl | h
  · simp [mT_q]; omega
  · have := stitchTail_q_range (b + 1) G qQ t h; omega

private theorem se_fm_true (s qQ : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (stitchTail s 0 qQ) (wcfg s xt yt wl (some true) wr) =
      some (mT s s (some (some true)) Move.L none) := by
  simp only [stitchTail, stitchLayers, Nat.add_zero, List.nil_append, stitchEnd]
  exact firstMatch_pos _ _ _ (enT_true _ _)

private theorem se_fm_false (s qQ : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (stitchTail s 0 qQ) (wcfg s xt yt wl (some false) wr) =
      some (mT s s (some (some false)) Move.L none) := by
  simp only [stitchTail, stitchLayers, Nat.add_zero, List.nil_append, stitchEnd]
  rw [firstMatch_neg _ _ _ (by simp [mT, wcfg, enabled, optMatch]), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem se_fm_none (s qQ : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (stitchTail s 0 qQ) (wcfg s xt yt wl none wr) =
      some (mT s qQ (some none) Move.R none) := by
  simp only [stitchTail, stitchLayers, Nat.add_zero, List.nil_append, stitchEnd]
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem sl_fm_true (s g qQ : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (stitchTail s (g + 1) qQ) (wcfg s xt yt wl (some true) wr) =
      some (mT s s (some (some true)) Move.L none) := by
  rw [stitchTail, stitchLayers, List.append_assoc]
  refine firstMatch_append_left ?_
  simp only [stitchLayer]
  exact firstMatch_pos _ _ _ (enT_true _ _)

private theorem sl_fm_false (s g qQ : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (stitchTail s (g + 1) qQ) (wcfg s xt yt wl (some false) wr) =
      some (mT s s (some (some false)) Move.L none) := by
  rw [stitchTail, stitchLayers, List.append_assoc]
  refine firstMatch_append_left ?_
  simp only [stitchLayer]
  rw [firstMatch_neg _ _ _ (by simp [mT, wcfg, enabled, optMatch]), firstMatch_pos _ _ _ (enT_false _ _)]

private theorem sl_fm_none (s g qQ : Nat) (xt yt : Tape) (wl wr : List Sym) :
    firstMatch (stitchTail s (g + 1) qQ) (wcfg s xt yt wl none wr) =
      some (mT s (s + 1) (some none) Move.L (some (some true))) := by
  rw [stitchTail, stitchLayers, List.append_assoc]
  refine firstMatch_append_left ?_
  simp only [stitchLayer]
  rw [firstMatch_neg _ _ _ (enT_true_nil _ _), firstMatch_neg _ _ _ (enT_false_nil _ _),
    firstMatch_pos _ _ _ (by simp [mT, wcfg, enabled, optMatch])]

private theorem stitchTail_succ_eq (s g qQ : Nat) :
    stitchTail s (g + 1) qQ = stitchLayer s (s + 1) ++ stitchTail (s + 1) g qQ := by
  simp only [stitchTail, stitchLayers, List.append_assoc]
  rw [show s + (g + 1) = s + 1 + g by omega]

theorem stitchTail_run (qQ : Nat) :
    ∀ (g s : Nat) (xt yt : Tape) (L_base S wl wr_acc : List Sym) (c0 : Sym),
      IsSegs g L_base S →
      c0 :: wl = S ++ [none] →
      ∃ mid : List Bool,
        L_base.length + mid.length = S.length ∧
        RunsIn (stitchTail s g qQ) s (s + g + 1) (S.length + 1)
          (wcfg s xt yt wl c0 wr_acc)
          (wcfg qQ xt yt [none]
            (hd ((L_base.reverse ++ List.map some mid) ++ wr_acc))
            (((L_base.reverse ++ List.map some mid) ++ wr_acc).tail)) := by
  intro g
  induction g with
  | zero =>
      intro s xt yt L_base S wl wr_acc c0 hseg hcw
      cases hseg with
      | base _ hnb =>
          have hscan := sub_scanL_eq (sub := stitchTail s 0 qQ) (lo := s) (hi := s + 1) (s := s)
            (by omega) (by omega) (se_fm_true s qQ) (se_fm_false s qQ)
            L_base hnb xt yt wl wr_acc c0 none [] (by simpa [List.append_assoc] using hcw)
          have hend := RunsIn.singleW (sub := stitchTail s 0 qQ) (lo := s) (hi := s + 1)
            (by omega) (by omega) (se_fm_none s qQ xt yt [] (L_base.reverse ++ wr_acc))
            (applyT_R (xt := xt) (yt := yt) [] (L_base.reverse ++ wr_acc))
          refine ⟨[], by simp, ?_⟩
          simpa using RunsIn.trans hscan hend
  | succ k ih =>
      intro s xt yt L_base S wl wr_acc c0 hseg hcw
      cases hseg with
      | push htop hrest =>
          rename_i top rest
          have hscan := sub_scanL_eq (sub := stitchTail s (k + 1) qQ) (lo := s) (hi := s + (k + 1) + 1)
            (s := s) (by omega) (by omega) (sl_fm_true s k qQ) (sl_fm_false s k qQ)
            top htop xt yt wl wr_acc c0 none (rest ++ [none])
            (by simpa [List.append_assoc] using hcw)
          have hstep := RunsIn.singleW (sub := stitchTail s (k + 1) qQ) (lo := s) (hi := s + (k + 1) + 1)
            (by omega) (by omega)
            (sl_fm_none s k qQ xt yt (rest ++ [none]) (top.reverse ++ wr_acc))
            (applyT_Lw (b := some true) (xt := xt) (yt := yt) (rest ++ [none]) (top.reverse ++ wr_acc))
          obtain ⟨topR, htopR_eq, htopR_len⟩ := nbL_eq_map_some (nbL_reverse htop)
          have hwr_eq : some true :: (top.reverse ++ wr_acc) = List.map some (true :: topR) ++ wr_acc := by
            simp [htopR_eq]
          obtain ⟨mid_r, hmid_len, htail_raw⟩ :=
            ih (s + 1) xt yt L_base rest (rest ++ [none]).tail
              (List.map some (true :: topR) ++ wr_acc) (hd (rest ++ [none])) hrest (hd_cons_tail (by simp))
          have htail : RunsIn (stitchTail s (k + 1) qQ) s (s + (k + 1) + 1) (rest.length + 1)
              (wcfg (s + 1) xt yt (rest ++ [none]).tail (hd (rest ++ [none]))
                (some true :: (top.reverse ++ wr_acc)))
              (wcfg qQ xt yt [none]
                (hd ((L_base.reverse ++ List.map some (mid_r ++ true :: topR)) ++ wr_acc))
                (((L_base.reverse ++ List.map some (mid_r ++ true :: topR)) ++ wr_acc).tail)) := by
            have hem := RunsIn.embed (full := stitchTail s (k + 1) qQ)
              (p1 := stitchLayer s (s + 1)) (sub := stitchTail (s + 1) k qQ) (p2 := [])
              (lo := s + 1) (hi := s + 1 + k + 1) (lo' := s) (hi' := s + (k + 1) + 1)
              (by simpa using stitchTail_succ_eq s k qQ)
              (fun u hu => by have := stitchLayer_q_range s (s + 1) u hu; omega)
              (by omega) (by omega) htail_raw
            refine RunsIn.cast (by simp [hwr_eq]) ?_ hem
            simp [List.map_append, List.append_assoc]
          refine ⟨mid_r ++ true :: topR, ?_, ?_⟩
          · have htr : topR.length = top.length := by simpa using htopR_len
            simp only [List.length_append, List.length_cons]
            omega
          · have hstep_eq : top.length + (1 + (rest.length + 1)) = (top ++ none :: rest).length + 1 := by
              simp only [List.length_append, List.length_cons]; omega
            rw [← hstep_eq]
            exact RunsIn.trans hscan (RunsIn.trans hstep htail)

theorem stitchBackProg_run (b G qQ : Nat) (op : OracleProgram) (c k : Nat) (x : List Bool)
    (xt yt : Tape) (top L' wr : List Sym)
    (htop : nbL top)
    (hseg : IsSegs G (some false :: (List.map some (pairEncodeF (bitsOf op c k x))).reverse) L')
    (hwr : blL wr) :
    ∃ tail : List Bool, ∃ wr' : List Sym,
      blL wr' ∧
      top.length ≤ tail.length ∧
      let W := List.map some (packQF op c k x tail)
      RunsIn (stitchBackProg b (G + 1) qQ) b (b + (G + 1) + 2) ((top ++ none :: L').length + 2)
        (wcfg b xt yt ((top ++ none :: L') ++ [none]) none wr)
        (wcfg qQ xt yt [none] (hd (W ++ wr')) ((W ++ wr').tail)) := by
  let L_base := some false :: (List.map some (pairEncodeF (bitsOf op c k x))).reverse
  let S := top ++ none :: L'
  have hsegS : IsSegs (G + 1) L_base S := IsSegs.push htop hseg
  have hfm0 : firstMatch (stitchBackProg b (G + 1) qQ)
      (wcfg b xt yt (S ++ [none]) none wr) =
      some (mT b (b + 1) none Move.L none) := by
    simp [stitchBackProg, firstMatch, enabled, optMatch, mT, wcfg]
  have h0 := RunsIn.singleW (sub := stitchBackProg b (G + 1) qQ) (lo := b) (hi := b + (G + 1) + 2)
    (by omega) (by omega) hfm0 (applyT_L (xt := xt) (yt := yt) (S ++ [none]) wr)
  obtain ⟨tail, hlen, htail_raw⟩ :=
    stitchTail_run qQ (G + 1) (b + 1) xt yt L_base S (S ++ [none]).tail (none :: wr)
      (hd (S ++ [none])) hsegS (hd_cons_tail (by simp))
  have htail : RunsIn (stitchBackProg b (G + 1) qQ) b (b + (G + 1) + 2) (S.length + 1)
      (wcfg (b + 1) xt yt (S ++ [none]).tail (hd (S ++ [none])) (none :: wr))
      (wcfg qQ xt yt [none]
        (hd ((L_base.reverse ++ List.map some tail) ++ (none :: wr)))
        (((L_base.reverse ++ List.map some tail) ++ (none :: wr)).tail)) :=
    RunsIn.embed (full := stitchBackProg b (G + 1) qQ)
      (p1 := [mT b (b + 1) none Move.L none]) (sub := stitchTail (b + 1) (G + 1) qQ) (p2 := [])
      (lo := b + 1) (hi := b + 1 + (G + 1) + 1) (lo' := b) (hi' := b + (G + 1) + 2)
      (by simp [stitchBackProg])
      (fun u hu => by simp at hu; subst hu; simp [mT_q])
      (by omega) (by omega) htail_raw
  have hL'_le : L_base.length ≤ L'.length := IsSegs.length_le hseg
  have htop_le : top.length ≤ tail.length := by
    have hS_len : S.length = top.length + 1 + L'.length := by
      simp [S, List.length_append, List.length_cons]; omega
    omega
  have hwr' : blL (none :: wr) := by
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · rfl
    · exact hwr a hmem
  have hW_eq : L_base.reverse ++ List.map some tail = List.map some (packQF op c k x tail) := by
    simp only [L_base, packQF, List.reverse_cons, ← List.map_reverse, List.reverse_reverse,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
  refine ⟨tail, none :: wr, hwr', htop_le, ?_⟩
  rw [← hW_eq]
  have hrun := RunsIn.trans h0 htail
  have hsteps_eq : 1 + (S.length + 1) = (top ++ none :: L').length + 2 := by simp [S]; omega
  rw [hsteps_eq] at hrun
  exact RunsIn.cast (by simp [S, List.append_assoc]) (by simp [List.append_assoc]) hrun

private theorem wStr_packQF {op : OracleProgram} {c k : Nat} {x tail : List Bool}
    {xt yt : Tape} {wl wr : List Sym} (hwr : blL wr) :
    let W := List.map some (packQF op c k x tail)
    wStr (wcfg q xt yt wl (hd (W ++ wr)) ((W ++ wr).tail)).w = packQF op c k x tail := by
  intro W
  have hne : W ++ wr ≠ [] := by
    have h2 : 2 ≤ (packQF op c k x tail).length := packQF_len_ge op c k x tail
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [W, List.length_append, List.length_map, List.length_nil] at hlen
    omega
  change takeBits (hd (W ++ wr) :: (W ++ wr).tail) = packQF op c k x tail
  rw [hd_cons_tail hne]
  exact takeBits_map_append_blL hwr

-- ─────────────── 8.8 純算術上下界、detOpFull 與主定理 ───────────────

private theorem exp_beats_quad (k : Nat) : k * (k + 3) + 2 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ n ih =>
      cases n with
      | zero => decide
      | succ m =>
          cases m with
          | zero => decide
          | succ p =>
              have hstep : (p + 3) * (p + 6) + 2 = ((p + 2) * (p + 5) + 2) + (2 * p + 8) := by
                have h1 : (p + 3) * (p + 6) = (p + 2) * (p + 5) + (2 * p + 8) := by
                  rw [show p + 3 = (p + 2) + 1 by omega, Nat.add_mul (p + 2) 1 (p + 6),
                    Nat.one_mul, Nat.mul_add (p + 2) (p + 5) 1, Nat.mul_one]
                  omega
                omega
              have hle : 2 * p + 8 ≤ (p + 2) * (p + 5) + 2 := by
                have h1 : 2 * p + 8 ≤ 2 * (p + 5) := by omega
                have h2 : 2 * (p + 5) ≤ (p + 2) * (p + 5) := Nat.mul_le_mul_right (p + 5) (by omega)
                omega
              rw [Nat.pow_succ, Nat.mul_two]
              have hsum : (p + 3) * (p + 6) + 2 ≤ ((p + 2) * (p + 5) + 2) + ((p + 2) * (p + 5) + 2) := by
                omega
              exact Nat.le_trans hsum (Nat.add_le_add ih ih)

private theorem timeB_le_pow_add2 {c k n e M : Nat} (hc : c ≤ M) (h2M : 2 ≤ M)
    (hn : n ≤ M ^ e) : timeB c k n ≤ M ^ (k * e + 2) := by
  have h1M : 1 ≤ M := by omega
  have hpow : n ^ k ≤ (M ^ e) ^ k := Nat.pow_le_pow_left hn k
  rw [← Nat.pow_mul, Nat.mul_comm e k] at hpow
  have h1Mk : 1 ≤ M ^ (k * e) := one_le_pow_nat h1M (k * e)
  have h2c : 2 * c ≤ M * M := Nat.le_trans (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul_right M h2M)
  have heq1 : (2 * c) * M ^ (k * e) = c * M ^ (k * e) + c * M ^ (k * e) := by
    rw [Nat.two_mul, Nat.add_mul]
  have heq2 : (M * M) * M ^ (k * e) = M ^ (k * e + 2) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (M ^ (k * e)) (M * M)]
  simp only [timeB]
  calc c * n ^ k + c
      ≤ c * M ^ (k * e) + c := Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) c
    _ ≤ c * M ^ (k * e) + c * M ^ (k * e) := by
        have hc1 : c ≤ c * M ^ (k * e) := Nat.le_mul_of_pos_right c h1Mk
        exact Nat.add_le_add_left hc1 _
    _ = (2 * c) * M ^ (k * e) := heq1.symm
    _ ≤ (M * M) * M ^ (k * e) := Nat.mul_le_mul_right (M ^ (k * e)) h2c
    _ = M ^ (k * e + 2) := heq2

private theorem runLen_lower_bound (op : OracleProgram) (c k : Nat) (x : List Bool) :
    let M := (bitsOf op c k x).length
    6 ≤ M ∧ timeB c k (x.length + timeB c k x.length) ≤ M ^ (2 ^ (k + 2)) := by
  intro M
  have henc : 4 ≤ (encOProg op).length := encOProg_len_ge op
  have hM_eq : M = (encOProg op).length + (c + 1) + (k + 1) + x.length := by
    simp only [M, bitsOf, List.length_append, natEnc_len]
    omega
  have h6M : 6 ≤ M := by omega
  have h1M : 1 ≤ M := by omega
  have h2M : 2 ≤ M := by omega
  have hcM : c ≤ M := by omega
  have hxM : x.length ≤ M ^ 1 := by simpa using (by omega : x.length ≤ M)
  have ht1 : timeB c k x.length ≤ M ^ (k + 2) := by
    simpa [Nat.mul_one] using timeB_le_pow_add2 (k := k) hcM h2M hxM
  have hxMk2 : x.length ≤ M ^ (k + 2) :=
    Nat.le_trans (by omega : x.length ≤ M) (le_pow_pos h1M (by omega))
  have hsum : x.length + timeB c k x.length ≤ M ^ (k + 3) := by
    have h2 : x.length + timeB c k x.length ≤ 2 * M ^ (k + 2) := by omega
    have hMmul : 2 * M ^ (k + 2) ≤ M * M ^ (k + 2) := Nat.mul_le_mul_right _ h2M
    simpa [Nat.pow_succ, Nat.mul_comm] using Nat.le_trans h2 hMmul
  have ht2 : timeB c k (x.length + timeB c k x.length) ≤ M ^ (k * (k + 3) + 2) :=
    timeB_le_pow_add2 (k := k) hcM h2M hsum
  refine ⟨h6M, Nat.le_trans ht2 (Nat.pow_le_pow_right h1M (exp_beats_quad k))⟩

private theorem pow_add_one_le (M : Nat) : ∀ e : Nat, 1 ≤ e → M ^ e + 1 ≤ (M + 1) ^ e
  | 0, he => by omega
  | 1, _ => by simp
  | e + 2, _ => by
      have ih := pow_add_one_le M (e + 1) (by omega)
      have h1 : 1 ≤ (M + 1) ^ (e + 1) := one_le_pow_nat (Nat.succ_pos M) (e + 1)
      have hMp : M ^ (e + 1) ≤ (M + 1) ^ (e + 1) := Nat.pow_le_pow_left (Nat.le_succ M) (e + 1)
      rw [Nat.pow_succ (M + 1) (e + 1), Nat.mul_add, Nat.mul_one, Nat.pow_succ M (e + 1)]
      exact Nat.add_le_add (Nat.mul_le_mul_right M hMp) h1

private theorem poly_upper_bound (P C0 E n m : Nat) :
    C0 * (P + n + 1) ^ E ≤ timeB (C0 * (2 * (P + 1)) ^ E) E (n + m) := by
  have hPn : P + n + 1 ≤ (P + 1) * (n + 1) := by
    rw [Nat.add_mul P 1 (n + 1), Nat.mul_add P n 1, Nat.one_mul, Nat.mul_one]
    omega
  have hn1 : (n + 1) ^ E ≤ 2 ^ E * ((n + m) ^ E + 1) := by
    cases n with
    | zero =>
        simp only [Nat.zero_add, Nat.one_pow]
        have h2 : 0 < 2 ^ E := two_pow_pos E
        have h3 : 0 < m ^ E + 1 := Nat.succ_pos _
        exact Nat.mul_pos h2 h3
    | succ k =>
        have hk : k + 2 ≤ 2 * (k + 1 + m) := by omega
        have hp : (k + 2) ^ E ≤ (2 * (k + 1 + m)) ^ E := Nat.pow_le_pow_left hk E
        rw [Nat.mul_pow] at hp
        exact Nat.le_trans hp (Nat.mul_le_mul_left (2 ^ E) (Nat.le_succ _))
  calc C0 * (P + n + 1) ^ E
      ≤ C0 * ((P + 1) * (n + 1)) ^ E := Nat.mul_le_mul_left C0 (Nat.pow_le_pow_left hPn E)
    _ = C0 * ((P + 1) ^ E * (n + 1) ^ E) := by rw [Nat.mul_pow]
    _ ≤ C0 * ((P + 1) ^ E * (2 ^ E * ((n + m) ^ E + 1))) :=
        Nat.mul_le_mul_left C0 (Nat.mul_le_mul_left _ hn1)
    _ = C0 * (2 * (P + 1)) ^ E * ((n + m) ^ E + 1) := by
        rw [Nat.mul_pow 2 (P + 1) E]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ = timeB (C0 * (2 * (P + 1)) ^ E) E (n + m) := by
        simp [timeB, Nat.mul_add]

def detS1 : Nat := 5
def detS2 (op : OracleProgram) (c k : Nat) : Nat := detS1 + preLen op c k
def detS3 (op : OracleProgram) (c k : Nat) : Nat := detS2 op c k + 5
def detS4 (op : OracleProgram) (c k : Nat) : Nat := detS3 op c k + 11
def detS5 (op : OracleProgram) (c k : Nat) : Nat := detS4 op c k + 26 * (k + 2)
def detG (k : Nat) : Nat := 2 * (k + 2) + 1
def detSQ (op : OracleProgram) (c k : Nat) : Nat := detS5 op c k + detG k + 2

def detOpFull (op : OracleProgram) (c k : Nat) : OracleProgram :=
  { prog := bootProg ++
            wseqProg (preSym op c k) detS1 ++
            copyXProg (detS2 op c k) ++
            seedFromPairProg (detS3 op c k) ++
            sqRoundsProg (detS4 op c k) (k + 2) ++
            stitchBackProg (detS5 op c k) (detG k) (detSQ op c k)
    qQ := detSQ op c k
    qT := 1
    qF := 4 }

private theorem detOpFull_q_cases (op : OracleProgram) (c k : Nat) :
    ∀ t ∈ (detOpFull op c k).prog, t.q = 0 ∨ (5 ≤ t.q ∧ t.q < detSQ op c k) := by
  intro t ht
  simp only [detOpFull, List.mem_append] at ht
  rcases ht with ((((h1 | h2) | h3) | h4) | h5) | h6
  · left
    simp only [bootProg, List.mem_singleton] at h1
    subst h1; rfl
  · right
    have := wseqProg_q_range (preSym op c k) detS1 t h2
    rw [preSym_len] at this
    simp only [detS1, detS2, detS3, detS4, detS5, detG, detSQ] at *; omega
  · right
    have := copyXProg_q_range (detS2 op c k) t h3
    simp only [detS1, detS2, detS3, detS4, detS5, detG, detSQ] at *; omega
  · right
    have := seedFromPairProg_q_range (detS3 op c k) t h4
    simp only [detS1, detS2, detS3, detS4, detS5, detG, detSQ] at *; omega
  · right
    have := sqRoundsProg_q_range (detS4 op c k) (k + 2) t h5
    simp only [detS1, detS2, detS3, detS4, detS5, detG, detSQ] at *; omega
  · right
    have := stitchBackProg_q_range (detS5 op c k) (detG k) (detSQ op c k) t h6
    simp only [detS1, detS2, detS3, detS4, detS5, detG, detSQ] at *; omega

private theorem firstMatch_none_of_forall_ne (p : Program) (c : Config)
    (h : ∀ t ∈ p, t.q ≠ c.q) : firstMatch p c = none := by
  induction p with
  | nil => rfl
  | cons tr rest ih =>
      have hne : tr.q ≠ c.q := h tr (List.mem_cons_self ..)
      have hen : enabled tr c = false := by simp [enabled, hne]
      rw [firstMatch_neg tr rest c hen]
      exact ih (fun t ht => h t (List.mem_cons_of_mem tr ht))

private theorem detOpFull_halted_of_q (op : OracleProgram) (c k : Nat) (O : Oracle)
    {cfg : Config} (hq : cfg.q = 1 ∨ cfg.q = 4) :
    HaltedO (detOpFull op c k) O cfg := by
  have hsq : 5 ≤ detSQ op c k := by
    simp only [detSQ, detS5, detS4, detS3, detS2, detS1]; omega
  refine ⟨?_, firstMatch_none_of_forall_ne _ _ ?_⟩
  · rcases hq with hq | hq <;> simp [detOpFull, hq] <;> omega
  · intro t ht hteq
    rcases detOpFull_q_cases op c k t ht with h0 | ⟨h5, _⟩ <;> rcases hq with hq | hq <;> omega

private theorem runO_le_stall {op : OracleProgram} {O : Oracle} {m n : Nat} {cfg : Config}
    (hh : HaltedO op O (runO op O m cfg)) (hle : m ≤ n) :
    runO op O n cfg = runO op O m cfg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc, runO, ih, stepO_stall hh]

private theorem detOpFull_run_phase (op : OracleProgram) (c k : Nat) (x y : List Bool) :
    let preBits := (encOProg op).length + (c + 1) + (k + 1)
    let M := (bitsOf op c k x).length
    let N := M ^ (2 ^ (k + 2))
    let C0 := preLen op c k + 66 * (k + 2) + 27
    let K' := 4 * 2 ^ (k + 2)
    let C' := C0 * (2 * (preBits + 1)) ^ K'
    ∃ T_run : Nat, ∃ tail : List Bool, ∃ cfgQ : Config,
      runO (detOpFull op c k) collapseA T_run (initConfig x y) = cfgQ ∧
      cfgQ.q = (detOpFull op c k).qQ ∧
      wStr cfgQ.w = packQF op c k x tail ∧
      N ≤ tail.length ∧
      T_run + 1 ≤ timeB C' K' (x.length + y.length) := by
  intro preBits M N C0 K' C'
  have hpre_len_eq : (preSym op c k).length = preLen op c k := preSym_len op c k
  have hM_def : M = preBits + x.length := by
    simp only [M, preBits, bitsOf, List.length_append, natEnc_len]
    omega
  have hM6 : 6 ≤ M := (runLen_lower_bound op c k x).1
  have hM1 : 1 ≤ M := by omega
  -- 1. bootProg
  have h1 : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) 1
      (initConfig x y) (wcfg detS1 (ofStr x) (ofStr y) [] none []) := by
    refine RunsIn.embed (full := (detOpFull op c k).prog) (p1 := []) (sub := bootProg)
      (p2 := wseqProg (preSym op c k) detS1 ++ copyXProg (detS2 op c k) ++
        seedFromPairProg (detS3 op c k) ++ sqRoundsProg (detS4 op c k) (k + 2) ++
        stitchBackProg (detS5 op c k) (detG k) (detSQ op c k))
      (lo := 0) (hi := 5) (lo' := 0) (hi' := detSQ op c k)
      (by simp [detOpFull, List.append_assoc]) (fun _ hu => by simp at hu) (by omega)
      (by simp only [detSQ, detS5, detS4, detS3, detS2, detS1]; omega)
      (bootProg_run x y)
  -- 2a. wseqProg
  obtain ⟨wr2, hwr2, h2_raw⟩ :=
    run_wseq_in (preSym op c k) detS1 (ofStr x) (ofStr y) [] [] blL_nil
  have h2 : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) (preLen op c k)
      (wcfg detS1 (ofStr x) (ofStr y) [] none [])
      (wcfg (detS2 op c k) (xTape [] x) (ofStr y) (preSym op c k).reverse none wr2) := by
    rw [hpre_len_eq] at h2_raw
    have hem : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) (preLen op c k)
        (wcfg detS1 (ofStr x) (ofStr y) [] none [])
        (wcfg (detS1 + preLen op c k) (ofStr x) (ofStr y) ((preSym op c k).reverse ++ []) none wr2) :=
      RunsIn.embed (full := (detOpFull op c k).prog) (p1 := bootProg)
        (sub := wseqProg (preSym op c k) detS1)
        (p2 := copyXProg (detS2 op c k) ++ seedFromPairProg (detS3 op c k) ++
          sqRoundsProg (detS4 op c k) (k + 2) ++
          stitchBackProg (detS5 op c k) (detG k) (detSQ op c k))
        (lo := detS1) (hi := detS1 + preLen op c k) (lo' := 0) (hi' := detSQ op c k)
        (by simp [detOpFull, List.append_assoc])
        (fun u hu => by simp only [bootProg, List.mem_singleton] at hu; subst hu; simp [detS1])
        (by simp [detS1]) (by simp only [detSQ, detS5, detS4, detS3, detS2, detS1]; omega)
        h2_raw
    exact RunsIn.cast rfl (by simp [detS2, xTape_nil_ofStr]) hem
  -- 2b. copyXProg
  obtain ⟨xl3, wr3, hwr3, h3_raw⟩ :=
    copyXProg_run (detS2 op c k) x [] (preSym op c k).reverse wr2 (ofStr y) hwr2
  have hbits_rev :
      ((List.map some (pairEncode x)).reverse ++ (preSym op c k).reverse) =
      (List.map some (pairEncode (bitsOf op c k x))).reverse := by
    simp only [preSym, bitsOf]
    rw [← List.reverse_append, ← List.map_append, ← pairEncode_append]
    simp [List.append_assoc]
  have h3 : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) (3 * x.length + 1)
      (wcfg (detS2 op c k) (xTape [] x) (ofStr y) (preSym op c k).reverse none wr2)
      (wcfg (detS3 op c k) (xTape xl3 []) (ofStr y)
        (some false :: (List.map some (pairEncode (bitsOf op c k x))).reverse) none wr3) := by
    have hem : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) (3 * x.length + 1)
        (wcfg (detS2 op c k) (xTape [] x) (ofStr y) (preSym op c k).reverse none wr2)
        (wcfg (detS2 op c k + 5) (xTape xl3 []) (ofStr y)
          (some false :: ((List.map some (pairEncode x)).reverse ++ (preSym op c k).reverse)) none wr3) :=
      RunsIn.embed (full := (detOpFull op c k).prog)
        (p1 := bootProg ++ wseqProg (preSym op c k) detS1)
        (sub := copyXProg (detS2 op c k))
        (p2 := seedFromPairProg (detS3 op c k) ++ sqRoundsProg (detS4 op c k) (k + 2) ++
          stitchBackProg (detS5 op c k) (detG k) (detSQ op c k))
        (lo := detS2 op c k) (hi := detS2 op c k + 5) (lo' := 0) (hi' := detSQ op c k)
        (by simp [detOpFull, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, bootProg, List.mem_singleton] at hu
          rcases hu with rfl | hw
          · simp [detS2, detS1]; omega
          · have := wseqProg_q_range (preSym op c k) detS1 u hw
            rw [hpre_len_eq] at this
            simp only [detS2] at *; omega)
        (by simp only [detS2, detS1]; omega)
        (by simp only [detSQ, detS5, detS4, detS3, detS2]; omega)
        h3_raw
    exact RunsIn.cast rfl (by rw [hbits_rev]; simp [detS3]) hem
  -- 3. seedFromPairProg
  let xt3 := xTape xl3 []
  let yt3 := ofStr y
  obtain ⟨wr4, hwr4, h4_raw⟩ :=
    seedFromPairProg_run (detS3 op c k) (bitsOf op c k x) xt3 yt3 wr3 hwr3
  let L_base := some false :: (List.map some (pairEncodeF (bitsOf op c k x))).reverse
  have hnb_base : nbL L_base :=
    nbL_cons (by simp) _ (nbL_reverse (nbL_pairEncodeF _))
  have h4 : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) (1 + seedLoopSteps M 0)
      (wcfg (detS3 op c k) xt3 yt3
        (some false :: (List.map some (pairEncode (bitsOf op c k x))).reverse) none wr3)
      (wcfg (detS4 op c k) xt3 yt3 (repS M (some false) ++ none :: L_base ++ [none]) none wr4) := by
    have hem : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) (1 + seedLoopSteps M 0)
        (wcfg (detS3 op c k) xt3 yt3
          (some false :: (List.map some (pairEncode (bitsOf op c k x))).reverse) none wr3)
        (wcfg (detS3 op c k + 11) xt3 yt3
          (repS M (some false) ++ none :: some false ::
            (List.map some (pairEncodeF (bitsOf op c k x))).reverse ++ [none])
          none wr4) :=
      RunsIn.embed (full := (detOpFull op c k).prog)
        (p1 := bootProg ++ wseqProg (preSym op c k) detS1 ++ copyXProg (detS2 op c k))
        (sub := seedFromPairProg (detS3 op c k))
        (p2 := sqRoundsProg (detS4 op c k) (k + 2) ++
          stitchBackProg (detS5 op c k) (detG k) (detSQ op c k))
        (lo := detS3 op c k) (hi := detS3 op c k + 11) (lo' := 0) (hi' := detSQ op c k)
        (by simp [detOpFull, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, bootProg, List.mem_singleton] at hu
          rcases hu with (rfl | hw) | hc
          · simp only [tG_q, detS3, detS2, detS1]; omega
          · have := wseqProg_q_range (preSym op c k) detS1 u hw
            rw [hpre_len_eq] at this
            simp only [detS3, detS2] at *; omega
          · have := copyXProg_q_range (detS2 op c k) u hc
            simp only [detS3] at *; omega)
        (by simp only [detS3, detS2, detS1]; omega)
        (by simp only [detSQ, detS5, detS4, detS3]; omega)
        (by simpa [M] using h4_raw)
    exact RunsIn.cast rfl (by simp [detS4, L_base, List.append_assoc]) hem
  -- 4. sqRoundsProg
  obtain ⟨steps5, L5, wr5, hwr5, hseg5, h5_raw, h5_steps, h5_len⟩ :=
    sqRoundsProg_run (detS4 op c k) (k + 2) M hM1 xt3 yt3 L_base L_base wr4 0
      (IsSegs.base L_base hnb_base) hwr4
  have h5 : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) steps5
      (wcfg (detS4 op c k) xt3 yt3 (repS M (some false) ++ none :: L_base ++ [none]) none wr4)
      (wcfg (detS5 op c k) xt3 yt3 (repS N (some false) ++ none :: L5 ++ [none]) none wr5) := by
    have hem : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) steps5
        (wcfg (detS4 op c k) xt3 yt3 (repS M (some false) ++ none :: (L_base ++ [none])) none wr4)
        (wcfg (detS4 op c k + 26 * (k + 2)) xt3 yt3 (repS N (some false) ++ none :: (L5 ++ [none])) none wr5) :=
      RunsIn.embed (full := (detOpFull op c k).prog)
        (p1 := bootProg ++ wseqProg (preSym op c k) detS1 ++ copyXProg (detS2 op c k) ++
          seedFromPairProg (detS3 op c k))
        (sub := sqRoundsProg (detS4 op c k) (k + 2))
        (p2 := stitchBackProg (detS5 op c k) (detG k) (detSQ op c k))
        (lo := detS4 op c k) (hi := detS4 op c k + 26 * (k + 2)) (lo' := 0) (hi' := detSQ op c k)
        (by simp [detOpFull, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, bootProg, List.mem_singleton] at hu
          rcases hu with ((rfl | hw) | hc) | hs
          · simp only [tG_q, detS4, detS3, detS2, detS1]; omega
          · have := wseqProg_q_range (preSym op c k) detS1 u hw
            rw [hpre_len_eq] at this
            simp only [detS4, detS3, detS2] at *; omega
          · have := copyXProg_q_range (detS2 op c k) u hc
            simp only [detS4, detS3] at *; omega
          · have := seedFromPairProg_q_range (detS3 op c k) u hs
            simp only [detS4] at *; omega)
        (by simp only [detS4, detS3, detS2, detS1]; omega)
        (by simp only [detSQ, detS5, detS4]; omega)
        (by simpa [N] using h5_raw)
    exact RunsIn.cast (by simp [List.append_assoc]) (by simp [detS5, List.append_assoc]) hem
  -- 5. stitchBackProg
  have htop5 : nbL (repS N (some false)) := nbL_repS (by simp)
  have hseg5' : IsSegs (2 * (k + 2)) L_base L5 := by simpa using hseg5
  obtain ⟨tail, wr6, hwr6, htail_ge, h6_raw⟩ :=
    stitchBackProg_run (detS5 op c k) (2 * (k + 2)) (detSQ op c k) op c k x xt3 yt3
      (repS N (some false)) L5 wr5 htop5 hseg5' hwr5
  have htail_ge' : N ≤ tail.length := by simpa [repS_length] using htail_ge
  let top6 := repS N (some false)
  let steps6 := (top6 ++ none :: L5).length + 2
  have h6 : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) steps6
      (wcfg (detS5 op c k) xt3 yt3 (repS N (some false) ++ none :: L5 ++ [none]) none wr5)
      (wcfg (detSQ op c k) xt3 yt3 [none]
        (hd (List.map some (packQF op c k x tail) ++ wr6))
        ((List.map some (packQF op c k x tail) ++ wr6).tail)) := by
    have hem : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) steps6
        (wcfg (detS5 op c k) xt3 yt3 ((repS N (some false) ++ none :: L5) ++ [none]) none wr5)
        (wcfg (detSQ op c k) xt3 yt3 [none]
          (hd (List.map some (packQF op c k x tail) ++ wr6))
          ((List.map some (packQF op c k x tail) ++ wr6).tail)) :=
      RunsIn.embed (full := (detOpFull op c k).prog)
        (p1 := bootProg ++ wseqProg (preSym op c k) detS1 ++ copyXProg (detS2 op c k) ++
          seedFromPairProg (detS3 op c k) ++ sqRoundsProg (detS4 op c k) (k + 2))
        (sub := stitchBackProg (detS5 op c k) (detG k) (detSQ op c k))
        (p2 := [])
        (lo := detS5 op c k) (hi := detS5 op c k + detG k + 2) (lo' := 0) (hi' := detSQ op c k)
        (by simp [detOpFull, List.append_assoc])
        (fun u hu => by
          simp only [List.mem_append, bootProg, List.mem_singleton] at hu
          rcases hu with (((rfl | hw) | hc) | hs) | hsq
          · simp only [tG_q, detS5, detS4, detS3, detS2, detS1]; omega
          · have := wseqProg_q_range (preSym op c k) detS1 u hw
            rw [hpre_len_eq] at this
            simp only [detS5, detS4, detS3, detS2] at *; omega
          · have := copyXProg_q_range (detS2 op c k) u hc
            simp only [detS5, detS4, detS3] at *; omega
          · have := seedFromPairProg_q_range (detS3 op c k) u hs
            simp only [detS5, detS4] at *; omega
          · have := sqRoundsProg_q_range (detS4 op c k) (k + 2) u hsq
            simp only [detS5] at *; omega)
        (by simp only [detS5, detS4, detS3, detS2, detS1]; omega)
        (by simp only [detSQ, detG]; omega)
        (by simpa [detG, steps6, top6] using h6_raw)
    exact RunsIn.cast (by simp [List.append_assoc]) rfl hem
  -- 合併全部 5 階段並執行於 runO
  let T_run := 1 + (preLen op c k + ((3 * x.length + 1) + ((1 + seedLoopSteps M 0) + (steps5 + steps6))))
  let cfgQ := wcfg (detSQ op c k) xt3 yt3 [none]
    (hd (List.map some (packQF op c k x tail) ++ wr6))
    ((List.map some (packQF op c k x tail) ++ wr6).tail)
  have hfull_run : RunsIn (detOpFull op c k).prog 0 (detSQ op c k) T_run (initConfig x y) cfgQ :=
    RunsIn.trans h1 (RunsIn.trans h2 (RunsIn.trans h3 (RunsIn.trans h4 (RunsIn.trans h5 h6))))
  have hrunO : runO (detOpFull op c k) collapseA T_run (initConfig x y) = cfgQ :=
    RunsIn.to_runO (p1 := []) (sub := (detOpFull op c k).prog) (p2 := [])
      (lo := 0) (hi := detSQ op c k) (by simp) (fun _ hu => by simp at hu)
      (by simp [detOpFull]) hfull_run
  have hwstr : wStr cfgQ.w = packQF op c k x tail := wStr_packQF hwr6
  -- 總步數界限
  have hMN : M ≤ N := le_pow_pos hM1 (two_pow_pos (k + 2))
  have h1N : 1 ≤ N + 1 := Nat.succ_pos N
  have hN_N4 : N + 1 ≤ (N + 1) ^ 4 := le_pow_pos h1N (by decide : 1 ≤ 4)
  have hN2_N4 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right h1N (by decide)
  have hxM : x.length ≤ N := by omega
  have hstep12 : 1 + preLen op c k + (3 * x.length + 1) + 1 ≤ (preLen op c k + 4) * (N + 1) ^ 4 := by
    have hlin : 1 + preLen op c k + (3 * x.length + 1) + 1 ≤ (preLen op c k + 4) * (N + 1) := by
      have : 3 * x.length + 3 ≤ 3 * (N + 1) := by omega
      have hmul : preLen op c k ≤ preLen op c k * (N + 1) := Nat.le_mul_of_pos_right _ h1N
      rw [Nat.add_mul]
      omega
    exact Nat.le_trans hlin (Nat.mul_le_mul_left _ hN_N4)
  have hstep3 : 1 + seedLoopSteps M 0 ≤ 16 * (N + 1) ^ 4 := by
    have hs := seedLoopSteps_le M 0
    have h8 : 8 * (M + 0) + 7 ≤ 8 * (M + 1) := by omega
    have hsq : (M + 1) * (8 * (M + 0) + 7) ≤ 8 * (M + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (M + 1) h8
      rw [Nat.pow_two, Nat.mul_left_comm]
      exact this
    have h1M2 : 1 ≤ (M + 1) ^ 2 := one_le_pow_nat (Nat.succ_pos M) 2
    have h16 : 1 + seedLoopSteps M 0 ≤ 16 * (M + 1) ^ 2 := by omega
    have hMN2 : (M + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right hMN 1) 2
    exact Nat.le_trans h16 (Nat.mul_le_mul_left 16 (Nat.le_trans hMN2 hN2_N4))
  have hLbase_len : L_base.length = 3 * M + 1 := by
    simp [L_base, M, pairEncodeF_len]
  have hstep6 : steps6 ≤ (2 * (k + 2) + 7) * (N + 1) ^ 4 := by
    have h6_def : steps6 = N + 1 + L5.length + 2 := by
      simp [steps6, top6, repS_length, List.length_append, List.length_cons]; omega
    have h2N2 : 2 * N + 2 = 2 * (N + 1) := by omega
    have h5l' : L5.length ≤ 3 * M + 1 + (k + 2) * (2 * (N + 1)) := by
      change L5.length ≤ L_base.length + (k + 2) * (2 * N + 2) at h5_len
      simpa [hLbase_len, h2N2] using h5_len
    have hlin : steps6 ≤ (2 * (k + 2) + 7) * (N + 1) := by
      have h3M : 3 * M + 4 ≤ 4 * (N + 1) := by omega
      have hk2N : (k + 2) * (2 * (N + 1)) = (2 * (k + 2)) * (N + 1) := by
        simp only [Nat.mul_assoc, Nat.mul_comm 2 (k + 2)]
      have hsum7 : 3 * (N + 1) + 4 * (N + 1) + (2 * (k + 2)) * (N + 1) =
          (2 * (k + 2) + 7) * (N + 1) := by
        rw [Nat.add_mul (2 * (k + 2)) 7 (N + 1), Nat.add_mul 3 4 (N + 1)]
        omega
      rw [h6_def]
      calc N + 1 + L5.length + 2
          ≤ (N + 1) + (3 * M + 4 + (2 * (k + 2)) * (N + 1)) := by rw [← hk2N]; omega
        _ ≤ 3 * (N + 1) + 4 * (N + 1) + (2 * (k + 2)) * (N + 1) := by omega
        _ = (2 * (k + 2) + 7) * (N + 1) := hsum7
    exact Nat.le_trans hlin (Nat.mul_le_mul_left _ hN_N4)
  have hT_pow4 : T_run + 1 ≤ C0 * (N + 1) ^ 4 := by
    have hk_steps : steps5 ≤ (64 * (k + 2)) * (N + 1) ^ 4 := by
      change steps5 ≤ (k + 2) * (64 * (N + 1) ^ 4) at h5_steps
      simpa [Nat.mul_assoc, Nat.mul_comm 64 (k + 2)] using h5_steps
    have hsum_all : T_run + 1 = (1 + preLen op c k + (3 * x.length + 1) + 1) +
        (1 + seedLoopSteps M 0) + steps5 + steps6 := by
      simp only [T_run]; omega
    have hadd4 : (preLen op c k + 4) * (N + 1) ^ 4 + 16 * (N + 1) ^ 4 +
        (64 * (k + 2)) * (N + 1) ^ 4 + (2 * (k + 2) + 7) * (N + 1) ^ 4 =
        C0 * (N + 1) ^ 4 := by
      simp only [C0]
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      have hcoef : preLen op c k + 4 + 16 + 64 * (k + 2) + (2 * (k + 2) + 7) =
          preLen op c k + 66 * (k + 2) + 27 := by omega
      rw [hcoef]
    rw [hsum_all]
    have hsum_le := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hstep12 hstep3) hk_steps) hstep6
    exact Nat.le_trans hsum_le (Nat.le_of_eq hadd4)
  have hNp1 : N + 1 ≤ (M + 1) ^ (2 ^ (k + 2)) :=
    pow_add_one_le M (2 ^ (k + 2)) (two_pow_pos (k + 2))
  have hNp1_4 : (N + 1) ^ 4 ≤ (M + 1) ^ K' := by
    have h := Nat.pow_le_pow_left hNp1 4
    rw [← Nat.pow_mul, show 2 ^ (k + 2) * 4 = K' by simp [K', Nat.mul_comm]] at h
    exact h
  have hT_ub : T_run + 1 ≤ timeB C' K' (x.length + y.length) := by
    have h1 := Nat.le_trans hT_pow4 (Nat.mul_le_mul_left C0 hNp1_4)
    rw [hM_def] at h1
    exact Nat.le_trans h1 (poly_upper_bound preBits C0 K' x.length y.length)
  exact ⟨T_run, tail, cfgQ, hrunO, rfl, hwstr, htail_ge', hT_ub⟩

theorem searchReduce_proof : SearchReduce := by
  intro L op c k hhalt hchar
  let preBits := (encOProg op).length + (c + 1) + (k + 1)
  let C0 := preLen op c k + 66 * (k + 2) + 27
  let K' := 4 * 2 ^ (k + 2)
  let C' := C0 * (2 * (preBits + 1)) ^ K'
  refine ⟨detOpFull op c k, C', K', ?_⟩
  intro x y
  obtain ⟨T_run, tail, cfgQ, hrunQ, hqQ, hwstr, htail_ge, hT_ub⟩ :=
    detOpFull_run_phase op c k x y
  have hstepQ : stepO (detOpFull op c k) collapseA cfgQ =
      { q := if collapseA (packQF op c k x tail) then 1 else 4,
        x := cfgQ.x, y := cfgQ.y, w := cfgQ.w } := by
    simp [stepO, hqQ, hwstr, detOpFull]
  have hrun_after :
      runO (detOpFull op c k) collapseA (T_run + 1) (initConfig x y) =
      { q := if collapseA (packQF op c k x tail) then 1 else 4,
        x := cfgQ.x, y := cfgQ.y, w := cfgQ.w } := by
    rw [runO, hrunQ, hstepQ]
  have hhalted_after :
      HaltedO (detOpFull op c k) collapseA (runO (detOpFull op c k) collapseA (T_run + 1) (initConfig x y)) := by
    rw [hrun_after]
    apply detOpFull_halted_of_q
    by_cases hcA : collapseA (packQF op c k x tail) = true <;> simp [hcA]
  have hstall := runO_le_stall hhalted_after hT_ub
  refine ⟨?_, ?_⟩
  · rw [hstall]; exact hhalted_after
  · rw [hstall, hrun_after]
    apply Bool.eq_iff_iff.mpr
    have hq_iff :
        ((({ q := if collapseA (packQF op c k x tail) then 1 else 4,
             x := cfgQ.x, y := cfgQ.y, w := cfgQ.w } : Config).q == 1) = true) ↔
        collapseA (packQF op c k x tail) = true := by
      by_cases hcA : collapseA (packQF op c k x tail) = true <;> simp [hcA]
    rw [hq_iff, collapseA_packQF_iff, hchar]
    have hrunLen_lb : timeB c k (x.length + timeB c k x.length) ≤ runLen (packQF op c k x tail) := by
      have h1 := (runLen_lower_bound op c k x).2
      have h2 := runLen_packQF_ge op c k x tail
      omega
    constructor
    · rintro ⟨y0, hy0, hacc⟩
      refine ⟨y0, hy0, ?_⟩
      have htime_le : timeB c k (x.length + y0.length) ≤ runLen (packQF op c k x tail) := by
        have hmono : x.length + y0.length ≤ x.length + timeB c k x.length := by omega
        have hpow : (x.length + y0.length) ^ k ≤ (x.length + timeB c k x.length) ^ k :=
          Nat.pow_le_pow_left hmono k
        have ht : timeB c k (x.length + y0.length) ≤ timeB c k (x.length + timeB c k x.length) := by
          simp only [timeB]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) c
        exact Nat.le_trans ht hrunLen_lb
      have hst := runO_le_stall (hhalt x y0) htime_le
      simpa [hst] using hacc
    · rintro ⟨y0, hy0, hacc⟩
      refine ⟨y0, hy0, ?_⟩
      have htime_le : timeB c k (x.length + y0.length) ≤ runLen (packQF op c k x tail) := by
        have hmono : x.length + y0.length ≤ x.length + timeB c k x.length := by omega
        have hpow : (x.length + y0.length) ^ k ≤ (x.length + timeB c k x.length) ^ k :=
          Nat.pow_le_pow_left hmono k
        have ht : timeB c k (x.length + y0.length) ≤ timeB c k (x.length + timeB c k x.length) := by
          simp only [timeB]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) c
        exact Nat.le_trans ht hrunLen_lb
      have hst := runO_le_stall (hhalt x y0) htime_le
      simpa [hst] using hacc

theorem bgs_collapsing : BGS_collapsing :=
  bgs_collapsing_of_searchReduce searchReduce_proof

theorem bgs_full : BGS_Theorem oracleWorld :=
  bgs_full_of_searchReduce searchReduce_proof

#print axioms PNPFrontier.searchReduce_proof
#print axioms PNPFrontier.bgs_collapsing
#print axioms PNPFrontier.bgs_full

end PNPFrontier
