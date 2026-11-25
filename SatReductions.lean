import Core
import Closure
import Reductions
import Frontier

/-!
# SatReductions —— SAT → 3-SAT 的等可滿足性歸約（純結構層，無 TM 編碼）

分步建置計畫：
1.（本步）`IsCNF3`、`varsCNF`、`maxVar` 上界、評估同餘引理、拆分反向語義引理
2. `splitClause` 正向（需輔助變數 fresh）與 `toCNF3` 的 disjoint 界引理
3. 核心定理 `sat_to3CNF : Satisfiable f ↔ Satisfiable (to3CNF f)`
-/

namespace PNPFrontier

-- ─────────── 1. 定義 ───────────

/-- 3-CNF：每條子句最多 3 個文字 -/
def IsCNF3 (f : CNF) : Prop := ∀ c ∈ f, c.length ≤ 3

/-- 以變數 `v` 表示的「取負」文字 -/
def negLit (v : Nat) : Lit := Lit.mk v false

/-- 子句出現的變數表 -/
def varsClause : Clause → List Nat
  | [] => []
  | l :: c => l.var :: varsClause c

/-- 公式出現的變數表 -/
def varsCNF : CNF → List Nat
  | [] => []
  | c :: f => varsClause c ++ varsCNF f

/-- 子句變數編號上界（無變數時為 0） -/
def maxClause : Clause → Nat
  | [] => 0
  | l :: c => max l.var (maxClause c)

/-- 公式變數編號上界 `maxVar f` -/
def maxVar : CNF → Nat
  | [] => 0
  | c :: f => max (maxClause c) (maxVar f)

/-- 拆分長子句：`l :: rest` 拆成 `([l] ++ rest.take 1 ++ [¬v])` 與 `([v] ++ rest.drop 1)`；
短子句（長 ≤ 3）由前四個分支原樣返回 -/
def splitClause : Nat → Clause → Clause × Clause
  | _, [] => ([], [])
  | _, [a] => ([a], [])
  | _, [a, b] => ([a, b], [])
  | _, [a, b, c] => ([a, b, c], [])
  | v, l :: rest => ([l] ++ rest.take 1 ++ [negLit v], [Lit.mk v true] ++ rest.drop 1)

-- ─────────── 2. 變數 membership 技術引理 ───────────

@[simp] theorem varsClause_nil : varsClause [] = [] := rfl

@[simp] theorem varsClause_cons (l : Lit) (c : Clause) :
    varsClause (l :: c) = l.var :: varsClause c := rfl

@[simp] theorem varsCNF_nil : varsCNF [] = [] := rfl

@[simp] theorem varsCNF_cons (c : Clause) (f : CNF) :
    varsCNF (c :: f) = varsClause c ++ varsCNF f := rfl

theorem mem_varsClause {c : Clause} {v : Nat} :
    v ∈ varsClause c ↔ ∃ l ∈ c, l.var = v := by
  induction c with
  | nil =>
      refine Iff.intro (fun h => absurd h List.not_mem_nil) (fun ⟨l, hl, _⟩ => ?_)
      exact absurd hl List.not_mem_nil
  | cons l c ih =>
      rw [varsClause_cons, List.mem_cons, ih]
      refine Iff.intro ?_ ?_
      · intro h
        rcases h with hfl | hrest
        · exact ⟨l, List.mem_cons_self, hfl.symm⟩
        · obtain ⟨x, hx, hxv⟩ := hrest
          exact ⟨x, List.mem_cons_of_mem l hx, hxv⟩
      · intro ⟨x, hx, hxv⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hxv.symm
        · exact Or.inr ⟨x, hx, hxv⟩

theorem mem_varsCNF {f : CNF} {v : Nat} :
    v ∈ varsCNF f ↔ ∃ c ∈ f, ∃ l ∈ c, l.var = v := by
  induction f with
  | nil =>
      refine Iff.intro (fun h => absurd h List.not_mem_nil) (fun ⟨c, hc, l, hl, _⟩ => ?_)
      exact absurd hc List.not_mem_nil
  | cons c f ih =>
      rw [varsCNF_cons, List.mem_append, ih]
      refine Iff.intro ?_ ?_
      · intro h
        rcases h with h1 | h2
        · obtain ⟨l, hl, hl'⟩ := mem_varsClause.mp h1
          exact ⟨c, List.mem_cons_self, l, hl, hl'⟩
        · obtain ⟨c', hc', l, hl, hl'⟩ := h2
          exact ⟨c', List.mem_cons_of_mem c hc', l, hl, hl'⟩
      · intro ⟨c', hc', l, hl, hl'⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Or.inl (mem_varsClause.mpr ⟨l, hl, hl'⟩)
        · exact Or.inr ⟨c', hc', l, hl, hl'⟩

-- ─────────── 3. maxVar 的上界性質 ───────────

theorem le_maxClause {c : Clause} : ∀ l ∈ c, l.var ≤ maxClause c := by
  induction c with
  | nil => intro l h; exact absurd h List.not_mem_nil
  | cons y ys ih =>
      intro l h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih l h) (Nat.le_max_right _ _)

theorem maxVar_ge {f : CNF} {c : Clause} (hc : c ∈ f) {l : Lit} (hl : l ∈ c) :
      l.var ≤ maxVar f := by
  revert hc
  induction f with
  | nil => intro hc; exact absurd hc List.not_mem_nil
  | cons g gs ih =>
      intro hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_trans (le_maxClause l hl) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih hc) (Nat.le_max_right _ _)

/-- 輔助變數 `maxVar f + 1` 嚴格大於任何出現在 `f` 中的變數 -/
theorem lt_succ_maxVar {f : CNF} {v : Nat}
      (h : ∃ c ∈ f, ∃ l ∈ c, l.var = v) : v < maxVar f + 1 := by
  obtain ⟨c, hc, l, hl, rfl⟩ := h
  exact Nat.lt_succ_of_le (maxVar_ge hc hl)

-- ─────────── 4. 評估同餘：在變數上不變則評估不變 ───────────

@[simp] theorem evalLit_pos (a : Assignment) (v : Nat) : evalLit a (Lit.mk v true) = a v := rfl

@[simp] theorem evalLit_neg (a : Assignment) (v : Nat) : evalLit a (negLit v) = !a v := rfl

theorem evalLit_congr {a a' : Assignment} (l : Lit) (h : a' l.var = a l.var) :
    evalLit a' l = evalLit a l := by
  cases l.pos with
  | true => simp [evalLit, h]
  | false => simp [evalLit, h]

theorem evalClause_congr {a a' : Assignment} : ∀ c : Clause,
      (∀ l ∈ c, a' l.var = a l.var) → evalClause a' c = evalClause a c
  | [], _ => rfl
  | l :: c, h => by
      have hl : a' l.var = a l.var := h l List.mem_cons_self
      have hc : ∀ x ∈ c, a' x.var = a x.var := fun x hx => h x (List.mem_cons_of_mem l hx)
      show (evalLit a' l || evalClause a' c) = (evalLit a l || evalClause a c)
      rw [evalLit_congr l hl, evalClause_congr c hc]

theorem evalCNF_congr {a a' : Assignment} : ∀ f : CNF,
      (∀ c ∈ f, ∀ l ∈ c, a' l.var = a l.var) → evalCNF a' f = evalCNF a f
  | [], _ => rfl
  | c :: f, h => by
      have hc : evalClause a' c = evalClause a c :=
        evalClause_congr c (h c List.mem_cons_self)
      show (evalClause a' c && evalCNF a' f) = (evalClause a c && evalCNF a f)
      rw [hc, evalCNF_congr f (fun x hx hl => h x (List.mem_cons_of_mem c hx) hl)]

theorem evalCNF_congr_of_vars {a a' : Assignment} (f : CNF)
      (h : ∀ v ∈ varsCNF f, a' v = a v) : evalCNF a' f = evalCNF a f :=
  evalCNF_congr f (fun c hc l hl => h _ (mem_varsCNF.mpr ⟨c, hc, l, hl, rfl⟩))

-- ─────────── 5. 拆分語義：反向（不需要 fresh） ───────────

/-- 核心局部引理：若拆分後的兩條子句同時被滿足，則原子句被滿足。
此方向完全不需要輔助變數的 fresh 條件。 -/
theorem split_correct {a : Assignment} {l : Lit} {rest : Clause} {v : Nat}
      (h1 : evalClause a ([l] ++ rest.take 1 ++ [negLit v]) = true)
      (h2 : evalClause a ([Lit.mk v true] ++ rest.drop 1) = true) :
      evalClause a (l :: rest) = true := by
  rw [evalClause, List.any_eq_true] at h1 h2 ⊢
  cases hb : evalLit a (Lit.mk v true) with
  | true =>
    rw [evalLit_pos] at hb
    obtain ⟨x, hx, hp⟩ := h1
    rcases List.mem_append.mp hx with hx1 | hxv
    · rcases List.mem_append.mp hx1 with hx1 | hxm
      · rw [List.mem_singleton] at hx1
        subst hx1
        exact ⟨_, List.mem_cons_self, hp⟩
      · exact ⟨_, List.mem_cons_of_mem l (List.take_subset 1 rest hxm), hp⟩
    · rw [List.mem_singleton] at hxv
      subst hxv
      rw [evalLit_neg, hb] at hp
      exact absurd hp (by decide)
  | false =>
    rw [evalLit_pos] at hb
    obtain ⟨y, hy, hyp⟩ := h2
    rcases List.mem_append.mp hy with hy1 | hym
    · rw [List.mem_singleton] at hy1
      subst hy1
      rw [evalLit_pos] at hyp
      rw [hb] at hyp
      exact absurd hyp (by decide)
    · exact ⟨_, List.mem_cons_of_mem l (List.drop_subset 1 rest hym), hyp⟩

-- ─────────── 6. 可計算的轉換：chain3 / splitChain / toCNF3 ───────────

/-- `chain3 n p s`：把 `(p ∨ s)`（`p` 為 carry 的文字，`s` 為原始子句的嚴格後綴）
轉換為長度 ≤ 3 的子句鏈；輔助變數一律取 `n, n+1, …`（嚴格遞增 ⇒ 兩兩相異）。
回傳（新子句列表, 下一個可用的輔助變數編號）。 -/
def chain3 : Nat → Lit → Clause → List Clause × Nat
  | n, p, [] => ([[p]], n)
  | n, p, x :: rest' =>
      match rest' with
      | [] => ([[p, x]], n)
      | y :: rest'' =>
          match rest'' with
          | [] => ([[p, x, y]], n)
          | _ :: _ =>
              let e := chain3 (n + 1) (Lit.mk n true) rest'
              ([p, x, negLit n] :: e.1, e.2)

/-- 子句轉換：長度 ≤ 3 原樣保留；長度 ≥ 4 走 chain3 -/
def splitChain : Nat → Clause → List Clause × Nat
  | n, [] => ([[],], n)
  | n, [a] => ([[a]], n)
  | n, [a, b] => ([[a, b]], n)
  | n, a :: b :: c :: rest => chain3 n a (b :: c :: rest)


/-- 整份公式的轉換：`toCNF3 n g` 回傳（3-CNF, 下一個可用輔助變數），
前提條件由呼叫端保證 `n` 嚴格大於 `g` 中所有原始變數 -/
def toCNF3 : Nat → CNF → CNF × Nat
  | n, [] => ([], n)
  | n, c :: rest =>
      let e := splitChain n c
      let r := toCNF3 e.2 rest
      (e.1 ++ r.1, r.2)

/-- 核心歸約 `to3CNF`：輔助變數從 `maxVar f + 1` 起算 -/
def to3CNF (f : CNF) : CNF := (toCNF3 (maxVar f + 1) f).1

-- ─────────── 7. 轉換的結構界：長度、單調性、變數 disjoint ───────────

@[simp] theorem chain3_nil (n : Nat) (p : Lit) : chain3 n p [] = ([[p]], n) := rfl

@[simp] theorem chain3_one (n : Nat) (p x : Lit) : chain3 n p [x] = ([[p, x]], n) := rfl

@[simp] theorem chain3_two (n : Nat) (p x y : Lit) : chain3 n p [x, y] = ([[p, x, y]], n) := rfl

@[simp] theorem chain3_step (n : Nat) (p x y z : Lit) (rest : Clause) :
      chain3 n p (x :: y :: z :: rest) =
        ([p, x, negLit n] :: (chain3 (n + 1) (Lit.mk n true) (y :: z :: rest)).1,
         (chain3 (n + 1) (Lit.mk n true) (y :: z :: rest)).2) := rfl

@[simp] theorem splitChain_nil (n : Nat) : splitChain n [] = ([[]], n) := rfl

@[simp] theorem splitChain_one (n : Nat) (a : Lit) : splitChain n [a] = ([[a]], n) := rfl

@[simp] theorem splitChain_two (n : Nat) (a b : Lit) : splitChain n [a, b] = ([[a, b]], n) := rfl

@[simp] theorem splitChain_long (n : Nat) (a b c : Lit) (rest : Clause) :
      splitChain n (a :: b :: c :: rest) = chain3 n a (b :: c :: rest) := rfl

@[simp] theorem toCNF3_nil (n : Nat) : toCNF3 n [] = ([], n) := rfl

@[simp] theorem toCNF3_cons (n : Nat) (c : Clause) (rest : CNF) :
      toCNF3 n (c :: rest) =
        ((splitChain n c).1 ++ (toCNF3 (splitChain n c).2 rest).1,
         (toCNF3 (splitChain n c).2 rest).2) := rfl

theorem chain3_length_le : ∀ (n : Nat) (p : Lit) (s : Clause),
      ∀ d ∈ (chain3 n p s).1, d.length ≤ 3
  | _, p, [] => fun d hd => by simp [chain3_nil] at hd; subst hd; simp
  | _, p, [x] => fun d hd => by simp [chain3_one] at hd; subst hd; simp
  | _, p, [x, y] => fun d hd => by simp [chain3_two] at hd; subst hd; simp
  | n, p, x :: y :: z :: rest => by
      rw [chain3_step]
      intro d hd
      rw [List.mem_cons] at hd
      rcases hd with rfl | hd
      · simp
      · exact chain3_length_le (n + 1) (Lit.mk n true) (y :: z :: rest) d hd

theorem splitChain_length_le : ∀ (n : Nat) (c : Clause),
      ∀ d ∈ (splitChain n c).1, d.length ≤ 3
  | n, [], d, hd => by rw [splitChain_nil] at hd; simp at hd; subst hd; simp
  | _, [a], d, hd => by simp [splitChain_one] at hd; subst hd; simp
  | _, [a, b], d, hd => by simp [splitChain_two] at hd; subst hd; simp
  | n, a :: b :: c :: rest, d, hd => by
      rw [splitChain_long] at hd
      exact chain3_length_le n a (b :: c :: rest) d hd

theorem toCNF3_length_le : ∀ (n : Nat) (g : CNF), ∀ d ∈ (toCNF3 n g).1, d.length ≤ 3
  | n, [], d, hd => by rw [toCNF3_nil] at hd; exact absurd hd (by simp)
  | n, c :: rest, d, hd => by
      rw [toCNF3_cons] at hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact splitChain_length_le n c d hd
      · exact toCNF3_length_le (splitChain n c).2 rest d hd

theorem IsCNF3_to3CNF : ∀ f : CNF, IsCNF3 (to3CNF f) := by
  intro f d hd
  exact toCNF3_length_le (maxVar f + 1) f d hd

-- ─────────── 8. 語義（反向）：轉換保持可滿足性 ───────────

/-- 局部結合引理：(p ∨ x ∨ ¬z) ∧ (z ∨ y ∨ z' ∨ rest) ⟹ (p ∨ x ∨ y ∨ z' ∨ rest) -/
theorem chain3_join (a : Assignment) (p x y z : Lit) (rest : Clause) (v : Nat)
      (h1 : evalClause a [p, x, negLit v] = true)
      (h2 : evalClause a (Lit.mk v true :: y :: z :: rest) = true) :
      evalClause a (p :: x :: y :: z :: rest) = true := by
  rw [evalClause, List.any_eq_true] at h1 h2 ⊢
  cases hb : evalLit a (Lit.mk v true) with
  | true =>
    rw [evalLit_pos] at hb
    obtain ⟨d, hd, hp⟩ := h1
    rw [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨_, List.mem_cons_self, hp⟩
    · rw [List.mem_cons] at hd
      rcases hd with rfl | hdv
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp⟩
      · rw [List.mem_singleton] at hdv
        subst hdv
        rw [evalLit_neg, hb] at hp
        exact absurd hp (by decide)
  | false =>
    rw [evalLit_pos] at hb
    obtain ⟨d, hd, hp⟩ := h2
    rw [List.mem_cons] at hd
    rcases hd with rfl | hd
    · rw [evalLit_pos] at hp
      rw [hb] at hp
      exact absurd hp (by decide)
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd), hp⟩

theorem chain3_backward (a : Assignment) : ∀ (n : Nat) (p : Lit) (s : Clause),
      (∀ d ∈ (chain3 n p s).1, evalClause a d = true) → evalClause a (p :: s) = true
  | _, p, [] => fun h => h [p] (by simp [chain3_nil])
  | _, p, [x] => fun h => h [p, x] (by simp [chain3_one])
  | _, p, [x, y] => fun h => h [p, x, y] (by simp [chain3_two])
  | n, p, x :: y :: z :: rest => fun h =>
      chain3_join a p x y z rest n
        (h [p, x, negLit n] (by rw [chain3_step]; exact List.mem_cons_self))
        (chain3_backward a (n + 1) (Lit.mk n true) (y :: z :: rest)
          (fun d hd => h d (by rw [chain3_step]; exact List.mem_cons_of_mem _ hd)))

theorem splitChain_backward (a : Assignment) : ∀ (n : Nat) (c : Clause),
      (∀ d ∈ (splitChain n c).1, evalClause a d = true) → evalClause a c = true
  | _, [] => fun h => h [] (by simp [splitChain_nil])
  | _, [a'] => fun h => h [a'] (by simp [splitChain_one])
  | _, [a', b'] => fun h => h [a', b'] (by simp [splitChain_two])
  | n, x :: y :: z :: rest => fun h =>
      chain3_backward a n x (y :: z :: rest) fun d hd => h d (by rw [splitChain_long]; exact hd)

theorem toCNF3_backward (a : Assignment) : ∀ (n : Nat) (g : CNF),
      evalCNF a (toCNF3 n g).1 = true → evalCNF a g = true
  | _, [] => fun h => h
  | n, c :: rest => fun h => by
      rw [toCNF3_cons] at h
      have hall := (List.all_eq_true (p := evalClause a)).mp h
      have h1 : ∀ d ∈ (splitChain n c).1, evalClause a d = true :=
        fun d hd => hall d (List.mem_append.mpr (Or.inl hd))
      have h2 : ∀ d ∈ (toCNF3 (splitChain n c).2 rest).1, evalClause a d = true :=
        fun d hd => hall d (List.mem_append.mpr (Or.inr hd))
      have hc : evalClause a c = true := splitChain_backward a n c h1
      have hrest : evalCNF a rest = true :=
        toCNF3_backward a (splitChain n c).2 rest ((List.all_eq_true (p := evalClause a)).mpr h2)
      show (evalClause a c && evalCNF a rest) = true
      rw [hc, hrest]
      rfl

/-- 反向：轉換後的公式可滿足 ⟹ 原公式可滿足 -/
theorem sat_toCNF3_backward : ∀ (n : Nat) (g : CNF),
      Satisfiable ((toCNF3 n g).1) → Satisfiable g
  | _n, _g, ⟨a, ha⟩ => ⟨a, toCNF3_backward a _n _g ha⟩

/-- 核心定理的後半：`Satisfiable (to3CNF f) → Satisfiable f` -/
theorem sat_to3CNF_backward : ∀ f : CNF, Satisfiable (to3CNF f) → Satisfiable f := by
  intro f h
  exact sat_toCNF3_backward (maxVar f + 1) f h

-- ─────────── 9. 變數界與輔助變數單調性 ───────────

theorem chain3_vars_bound : ∀ (n : Nat) (p : Lit) (s : Clause),
      ∀ v ∈ varsCNF ((chain3 n p s).1), v < n → ∃ l ∈ (p :: s), l.var = v
  | _, p, [] => fun v hd hv => by
      rw [chain3_nil] at hd
      simp at hd
      subst hd
      exact ⟨p, List.mem_cons_self, rfl⟩
  | _, p, [x] => fun v hd hv => by
      rw [chain3_one] at hd
      simp at hd
      rcases hd with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  | _, p, [x, y] => fun v hd hv => by
      rw [chain3_two] at hd
      simp at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  | n, p, x :: y :: z :: rest => fun v hd hv => by
      rw [chain3_step] at hd
      rw [varsCNF_cons, List.mem_append] at hd
      rcases hd with hd | hd
      · obtain ⟨l, hl, hl'⟩ := mem_varsClause.mp hd
        rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, hl'⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hl'⟩
        · rw [negLit] at hl'
          simp at hl'
          subst hl'
          omega
      · obtain ⟨l, hl, hl'⟩ :=
          chain3_vars_bound (n + 1) (Lit.mk n true) (y :: z :: rest) v hd
            (Nat.lt_succ_of_lt hv)
        rw [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp at hl'
          subst hl'
          omega
        · exact ⟨l, List.mem_cons_of_mem p (List.mem_cons_of_mem x hl), hl'⟩

theorem chain3_snd_ge : ∀ (n : Nat) (p : Lit) (s : Clause), n ≤ (chain3 n p s).2
  | _, _, [] => Nat.le_refl _
  | _, _, [_] => Nat.le_refl _
  | _, _, [_, _] => Nat.le_refl _
  | n, p, x :: y :: z :: rest => by
      rw [chain3_step]
      exact Nat.le_trans (Nat.le_succ n) (chain3_snd_ge (n + 1) (Lit.mk n true) (y :: z :: rest))

theorem splitChain_vars_bound : ∀ (n : Nat) (c : Clause),
      ∀ v ∈ varsCNF ((splitChain n c).1), v < n → ∃ l ∈ c, l.var = v
  | _, [] => fun v hd hv => absurd hd (by simp)
  | _, [a'] => fun v hd hv => by
      rw [splitChain_one] at hd
      simp at hd
      subst hd
      exact ⟨a', List.mem_cons_self, rfl⟩
  | _, [a', b'] => fun v hd hv => by
      rw [splitChain_two] at hd
      simp at hd
      rcases hd with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  | n, x :: y :: z :: rest => fun v hd hv => by
      rw [splitChain_long] at hd
      obtain ⟨l, hl, hl'⟩ := chain3_vars_bound n x (y :: z :: rest) v hd hv
      exact ⟨l, hl, hl'⟩

theorem splitChain_snd_ge : ∀ (n : Nat) (c : Clause), n ≤ (splitChain n c).2
  | _, [] => Nat.le_refl _
  | _, [_] => Nat.le_refl _
  | _, [_, _] => Nat.le_refl _
  | n, x :: y :: z :: rest => by
      rw [splitChain_long]
      exact chain3_snd_ge n x (y :: z :: rest)

@[simp] theorem varsCNF_append_nil (f : CNF) : varsCNF ([] ++ f) = varsCNF f := by simp

theorem varsCNF_append (l1 l2 : CNF) : varsCNF (l1 ++ l2) = varsCNF l1 ++ varsCNF l2 := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [ih, List.append_assoc]

theorem mem_varsCNF_append (l1 l2 : CNF) (v : Nat) :
      v ∈ varsCNF (l1 ++ l2) ↔ v ∈ varsCNF l1 ∨ v ∈ varsCNF l2 := by
  rw [varsCNF_append, List.mem_append]

theorem toCNF3_vars_bound : ∀ (n : Nat) (g : CNF),
      ∀ v ∈ varsCNF ((toCNF3 n g).1), v < n → ∃ c ∈ g, ∃ l ∈ c, l.var = v
  | _, [] => fun v hd hv => absurd hd (by rw [toCNF3_nil]; simp)
  | n, c :: rest => fun v hd hv => by
      rw [toCNF3_cons] at hd
      rw [mem_varsCNF_append] at hd
      rcases hd with hd | hd
      · obtain ⟨l, hl, hl'⟩ := splitChain_vars_bound n c v hd hv
        exact ⟨c, List.mem_cons_self, l, hl, hl'⟩
      · have hlt : v < (splitChain n c).2 :=
          Nat.lt_of_lt_of_le hv (splitChain_snd_ge n c)
        obtain ⟨c', hc', l, hl, hl'⟩ := toCNF3_vars_bound (splitChain n c).2 rest v hd hlt
        exact ⟨c', List.mem_cons_of_mem c hc', l, hl, hl'⟩

theorem toCNF3_snd_ge : ∀ (n : Nat) (g : CNF), n ≤ (toCNF3 n g).2
  | _, [] => Nat.le_refl _
  | n, c :: rest => by
      rw [toCNF3_cons]
      exact Nat.le_trans (splitChain_snd_ge n c)
        (toCNF3_snd_ge (splitChain n c).2 rest)

-- ─────────── 10. 賦值擴張機制 ───────────

/-- 在變數 `v` 處改指定賦值 -/
def extendAt (a : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun u => if u == v then b else a u

theorem extendAt_eq (a : Assignment) (v : Nat) (b : Bool) : extendAt a v b v = b := by
  simp [extendAt, nat_beq_self]

theorem extendAt_ne (a : Assignment) (v u : Nat) (b : Bool) (hu : ¬ u = v) :
      extendAt a v b u = a u := by
  simp [extendAt, nat_beq_iff, hu]

/-- 若 `p ∨ x ∨ s` 為真而 `p ∨ x` 為假，則 `x ∨ s` 為真 -/
theorem clause_split_discharge {a : Assignment} {p x : Lit} {s : Clause}
      (h : evalClause a (p :: x :: s) = true) (hpx : evalClause a [p, x] = false) :
      evalClause a (x :: s) = true := by
  rw [evalClause, List.any_eq_true] at h ⊢
  have nh : ∀ d, d ∈ ([p, x] : List Lit) → evalLit a d ≠ true := by
      intro d hd hne
      have h2 : List.any ([p, x]) (evalLit a) = true := List.any_eq_true.mpr ⟨d, hd, hne⟩
      have h2' : evalClause a [p, x] = true := h2
      rw [hpx] at h2'
      exact absurd h2' (by decide)
  obtain ⟨d, hd, hp⟩ := h
  rw [List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact absurd hp (nh _ (by simp))
  · exact ⟨_, hd, hp⟩

-- ─────────── 11. 正向語義輔助引理 ───────────

theorem evalClause_append_or {a : Assignment} {c c' : Clause} (h : evalClause a c = true) :
      evalClause a (c ++ c') = true := by
  have h' : List.any c (evalLit a) = true := h
  rw [evalClause, List.any_append, h']
  simp

theorem evalClause_or_last_true {a : Assignment} {c : Clause} {l : Lit}
      (h : evalLit a l = true) : evalClause a (c ++ [l]) = true := by
  have key : List.any [l] (evalLit a) = true := by simpa using h
  rw [evalClause, List.any_append, key]
  simp

theorem evalClause_head_true {a : Assignment} {l : Lit} {s : Clause}
      (h : evalLit a l = true) : evalClause a (l :: s) = true := by
  show (evalLit a l || evalClause a s) = true
  rw [h]
  simp

theorem evalClause_tail_of_not {a : Assignment} {l : Lit} {s : Clause}
      (h : evalClause a (l :: s) = true) (hl : evalLit a l = false) : evalClause a s = true := by
  rw [show evalClause a (l :: s) = (evalLit a l || evalClause a s) from rfl] at h
  rw [hl] at h
  simpa using h

theorem evalLit_false_of_or_false {a : Assignment} {l x : Lit}
      (h : evalClause a [l, x] = false) : evalLit a x = false := by
  cases hb : evalLit a x with
  | true => simp [evalClause, hb] at h
  | false => rfl
theorem pair_var_lt {p x : Lit} {rest : Clause} {n : Nat} {l : Lit}
      (hvars : ∀ s ∈ (p :: x :: rest : List Lit), s.var < n) (hl : l ∈ ([p, x] : List Lit)) :
      l.var < n := by
  have hp : l = p ∨ l = x := by simpa using hl
  rcases hp with rfl | rfl <;> exact hvars _ (by simp)

theorem triple_neg_var_lt {p x : Lit} {rest : Clause} {n : Nat} {l : Lit}
      (hvars : ∀ s ∈ (p :: x :: rest : List Lit), s.var < n)
      (hl : l ∈ ([p, x, negLit n] : List Lit)) : l.var < n + 1 := by
  have hp : l = p ∨ l = x ∨ l = negLit n := by simpa using hl
  rcases hp with rfl | rfl | rfl
  · exact Nat.lt_succ_of_lt (hvars _ (by simp))
  · exact Nat.lt_succ_of_lt (hvars _ (by simp))
  · exact Nat.lt_succ_of_le (Nat.le_refl n)

theorem tail_var_ne {p x : Lit} {rest : Clause} {n : Nat} {l : Lit}
      (hvars : ∀ s ∈ (p :: x :: rest : List Lit), s.var < n) (hl : l ∈ (rest : List Lit)) :
      ¬ l.var = n := by
  intro hkey
  have hlt : l.var < n := hvars l (by simp [hl])
  omega

-- ─────────── 12. 正向語義：可滿足性可以提升到轉換後的公式 ───────────

/-- 鏈式拆分的正向：若 `(p ∨ s)` 被 `a` 滿足，且所有文字（包含 carry `p`）
的變數編號均小於 fresh 區間下限 `n`，則可自由賦值區間內的輔助變數，
使鏈上全部子句被滿足，且不改變 `n` 以下與鏈終點以上的賦值。 -/
theorem chain3_forward (a : Assignment) : ∀ (n : Nat) (p : Lit) (s : Clause),
      (∀ l ∈ (p :: s), l.var < n) → evalClause a (p :: s) = true →
      ∃ (b : Assignment), (∀ v, v < n → b v = a v) ∧
        (∀ v, (chain3 n p s).2 ≤ v → b v = a v) ∧ (∀ d ∈ (chain3 n p s).1, evalClause b d = true)
  | _, p, [] => fun _ h =>
      ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun d hd => by rw [chain3_nil] at hd; simp at hd; subst hd; exact h⟩
  | _, p, [x] => fun _ h =>
      ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun d hd => by rw [chain3_one] at hd; simp at hd; subst hd; exact h⟩
  | _, p, [x, y] => fun _ h =>
      ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun d hd => by rw [chain3_two] at hd; simp at hd; subst hd; exact h⟩
  | n, p, x :: y :: z :: rest => fun hvars h => by
      have hrec : ∀ l ∈ (Lit.mk n true :: y :: z :: rest : List Lit), l.var < n + 1 := by
        intro l hl
        have hp : l = Lit.mk n true ∨ l ∈ (y :: z :: rest : List Lit) := by simpa using hl
        rcases hp with rfl | hl
        · exact Nat.lt_succ_of_le (Nat.le_refl n)
        · exact Nat.lt_of_lt_of_le (hvars l (by simp [hl])) (Nat.le_succ n)
      cases hb : evalClause a [p, x] with
      | true =>
          have hagree : ∀ k ∈ ([p, x] : List Lit), (extendAt a n true) k.var = a k.var := by
            intro k hk
            exact extendAt_ne a n (k.var) true (by have := pair_var_lt hvars hk; omega)
          have hcgr : evalClause (extendAt a n true) [p, x] = true := by
            rw [show evalClause (extendAt a n true) [p, x] = evalClause a [p, x] from
              evalClause_congr _ hagree]
            exact hb
          have h1 : evalClause (extendAt a n true) [p, x, negLit n] = true :=
            show evalClause (extendAt a n true) ([p, x] ++ [negLit n]) = true
              from evalClause_append_or hcgr
          have h2 : evalClause (extendAt a n true) (Lit.mk n true :: y :: z :: rest) = true := by
            apply evalClause_head_true
            rw [evalLit_pos, extendAt_eq]
          obtain ⟨b, hag1, hag2, hchain⟩ :=
            chain3_forward (extendAt a n true) (n + 1) (Lit.mk n true) (y :: z :: rest) hrec h2
          refine ⟨b, fun v hv => ?_, fun v hv => ?_, fun d hd => ?_⟩
          · rw [hag1 v (Nat.lt_succ_of_lt hv)]
            exact extendAt_ne a n v true (by omega)
          · rw [hag2 v hv]
            have key := chain3_snd_ge (n + 1) (Lit.mk n true) (y :: z :: rest)
            have hsnd : (chain3 n p (x :: y :: z :: rest)).2 =
                (chain3 (n + 1) (Lit.mk n true) (y :: z :: rest)).2 := rfl
            exact extendAt_ne a n v true (by omega)
          · rw [chain3_step] at hd
            rw [List.mem_cons] at hd
            rcases hd with rfl | hd
            · have hagree : ∀ k ∈ ([p, x, negLit n] : List Lit), b k.var =
                  extendAt a n true k.var := by
                intro k hk
                exact hag1 _ (triple_neg_var_lt hvars hk)
              have hkey : evalClause b [p, x, negLit n] =
                  evalClause (extendAt a n true) [p, x, negLit n] :=
                evalClause_congr _ hagree
              rw [hkey]
              exact h1
            · exact hchain d hd
      | false =>
          have hxr : evalClause a (x :: y :: z :: rest) = true := clause_split_discharge h hb
          have hx : evalLit a x = false := evalLit_false_of_or_false hb
          have hrest : evalClause a (y :: z :: rest) = true := evalClause_tail_of_not hxr hx
          have h1 : evalClause (extendAt a n false) [p, x, negLit n] = true :=
            show evalClause (extendAt a n false) ([p, x] ++ [negLit n]) = true
              from evalClause_or_last_true (by rw [evalLit_neg, extendAt_eq]; simp)
          have hagree : ∀ k ∈ (y :: z :: rest : List Lit), (extendAt a n false) k.var = a k.var := by
            intro k hk
            exact extendAt_ne a n (k.var) false (by have := tail_var_ne hvars hk; omega)
          have h2 : evalClause (extendAt a n false) (Lit.mk n true :: y :: z :: rest) = true := by
            show (evalLit (extendAt a n false) (Lit.mk n true) ||
                evalClause (extendAt a n false) (y :: z :: rest)) = true
            rw [evalLit_pos, extendAt_eq]
            rw [show evalClause (extendAt a n false) (y :: z :: rest) = evalClause a (y :: z :: rest) from
              evalClause_congr _ hagree, hrest]
            simp
          obtain ⟨b, hag1, hag2, hchain⟩ :=
            chain3_forward (extendAt a n false) (n + 1) (Lit.mk n true) (y :: z :: rest) hrec h2
          refine ⟨b, fun v hv => ?_, fun v hv => ?_, fun d hd => ?_⟩
          · rw [hag1 v (Nat.lt_succ_of_lt hv)]
            exact extendAt_ne a n v false (by omega)
          · rw [hag2 v hv]
            have key := chain3_snd_ge (n + 1) (Lit.mk n true) (y :: z :: rest)
            have hsnd : (chain3 n p (x :: y :: z :: rest)).2 =
                (chain3 (n + 1) (Lit.mk n true) (y :: z :: rest)).2 := rfl
            exact extendAt_ne a n v false (by omega)
          · rw [chain3_step] at hd
            rw [List.mem_cons] at hd
            rcases hd with rfl | hd
            · have hagree : ∀ k ∈ ([p, x, negLit n] : List Lit), b k.var =
                  extendAt a n false k.var := by
                intro k hk
                exact hag1 _ (triple_neg_var_lt hvars hk)
              have hkey : evalClause b [p, x, negLit n] =
                  evalClause (extendAt a n false) [p, x, negLit n] :=
                evalClause_congr _ hagree
              rw [hkey]
              exact h1
            · exact hchain d hd

-- ─────────── 13. 生成變數的上界（輔助變數永遠低於計數器）───────────

theorem head_vars_le {p x : Lit} {n m : Nat} (hp : p.var < n) (hx : x.var < n) (hnle : n + 1 ≤ m) :
      ∀ v ∈ varsClause ([p, x, negLit n] : Clause), v < m := by
  intro v hd
  obtain ⟨l, hl, rfl⟩ := mem_varsClause.mp hd
  rcases (by simpa using hl : l = p ∨ l = x ∨ l = negLit n) with h1 | h2 | h3
  · rw [h1]
    omega
  · rw [h2]
    omega
  · have hk : l.var = n := by rw [h3]; rfl
    omega

theorem chain3_vars_lt (n : Nat) (p : Lit) : ∀ (s : Clause), (∀ l ∈ (p :: s), l.var < n) →
      ∀ v ∈ varsCNF ((chain3 n p s).1), v < (chain3 n p s).2
  | [], hyp => by
      intro v hd
      rw [chain3_nil] at hd
      simp at hd
      subst hd
      exact hyp _ (by simp)
  | [x], hyp => by
      intro v hd
      rw [chain3_one] at hd
      simp at hd
      rcases hd with rfl | rfl
      · exact hyp _ (by simp)
      · exact hyp _ (by simp)
  | [x, y], hyp => by
      intro v hd
      rw [chain3_two] at hd
      simp at hd
      rcases hd with rfl | rfl | rfl
      · exact hyp _ (by simp)
      · exact hyp _ (by simp)
      · exact hyp _ (by simp)
  | x :: y :: z :: rest, hyp => by
      have hrec : ∀ l ∈ (Lit.mk n true :: y :: z :: rest : List Lit), l.var < n + 1 := by
        intro l hl
        have hp : l = Lit.mk n true ∨ l ∈ (y :: z :: rest : List Lit) := by simpa using hl
        rcases hp with rfl | hl
        · exact Nat.lt_succ_of_le (Nat.le_refl n)
        · exact Nat.lt_of_lt_of_le (hyp l (by simp [hl])) (Nat.le_succ n)
      have ih := chain3_vars_lt (n + 1) (Lit.mk n true) (y :: z :: rest) hrec
      intro v hd
      rw [chain3_step] at hd
      rw [varsCNF_cons, List.mem_append] at hd
      rcases hd with hd | hd
      · exact head_vars_le (hyp p (by simp)) (hyp x (by simp))
          (chain3_snd_ge (n + 1) (Lit.mk n true) (y :: z :: rest)) v hd
      · exact ih v hd

theorem splitChain_vars_lt (n : Nat) : ∀ (c : Clause), (∀ l ∈ c, l.var < n) →
      ∀ v ∈ varsCNF ((splitChain n c).1), v < (splitChain n c).2
  | [], _ => by intro v hd; rw [splitChain_nil] at hd; simp at hd
  | [x], hyp => by
      intro v hd
      rw [splitChain_one] at hd
      simp at hd
      rcases hd with rfl
      exact hyp _ (by simp)
  | [x, y], hyp => by
      intro v hd
      rw [splitChain_two] at hd
      simp at hd
      rcases hd with rfl | rfl
      · exact hyp _ (by simp)
      · exact hyp _ (by simp)
  | x :: y :: z :: rest, hyp => by
      rw [splitChain_long]
      exact chain3_vars_lt n x (y :: z :: rest) hyp

theorem toCNF3_vars_lt (n : Nat) : ∀ (g : CNF), (∀ c ∈ g, ∀ l ∈ c, l.var < n) →
      ∀ v ∈ varsCNF ((toCNF3 n g).1), v < (toCNF3 n g).2
  | [], _ => by intro v hd; rw [toCNF3_nil] at hd; simp at hd
  | c :: rest, hyp => by
      intro v hd
      rw [toCNF3_cons] at hd
      rw [mem_varsCNF_append] at hd
      rcases hd with hd | hd
      · have hcp : ∀ l ∈ c, l.var < n := by intro l hl; exact hyp c (by simp) l hl
        exact Nat.lt_of_lt_of_le (splitChain_vars_lt n c hcp v hd)
          (toCNF3_snd_ge (splitChain n c).2 rest)
      · refine toCNF3_vars_lt (splitChain n c).2 rest ?_ v hd
        intro c' hc' l hl
        exact Nat.lt_of_lt_of_le (hyp c' (by simp [hc']) l hl) (splitChain_snd_ge n c)

theorem evalCNF_append (a : Assignment) (l1 l2 : CNF) :
      evalCNF a (l1 ++ l2) = (evalCNF a l1 && evalCNF a l2) := by
  rw [evalCNF, List.all_append]
  rfl

-- ─────────── 14. splitChain / toCNF3 的正向提升 ───────────

theorem splitChain_forward (a : Assignment) : ∀ (n : Nat) (c : Clause),
      (∀ l ∈ c, l.var < n) → evalClause a c = true →
      ∃ (b : Assignment), (∀ v, v < n → b v = a v) ∧
        (∀ v, (splitChain n c).2 ≤ v → b v = a v) ∧
        (∀ d ∈ (splitChain n c).1, evalClause b d = true)
  | _, [], _, h => by simp [evalClause] at h
  | _, [x], _, h =>
      ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun d hd => by
        rw [splitChain_one] at hd
        simp at hd
        subst hd
        exact h⟩
  | _, [x, y], _, h =>
      ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun d hd => by
        rw [splitChain_two] at hd
        simp at hd
        subst hd
        exact h⟩
  | n, x :: y :: z :: rest, hyp, h => by
      obtain ⟨b, hag1, hag2, hchain⟩ := chain3_forward a n x (y :: z :: rest) hyp h
      exact ⟨b, hag1, hag2, fun d hd => hchain d hd⟩

theorem toCNF3_forward (a : Assignment) : ∀ (n : Nat) (g : CNF),
      (∀ c ∈ g, ∀ l ∈ c, l.var < n) → evalCNF a g = true →
      ∃ (b : Assignment), (∀ v, v < n → b v = a v) ∧ evalCNF b (toCNF3 n g).1 = true
  | _, [] => fun _ h => ⟨a, fun _ _ => rfl, h⟩
  | n, c :: rest => fun hyp h => by
      have hallall := List.all_eq_true.mp h
      have hc : evalClause a c = true := hallall c (by simp)
      have hall : evalCNF a rest = true :=
        List.all_eq_true.mpr fun c' hc' => hallall c' (by simp [hc'])
      have hcp : ∀ l ∈ c, l.var < n := by intro l hl; exact hyp c (by simp) l hl
      obtain ⟨b1, hag1, hagb, hchain⟩ := splitChain_forward a n c hcp hc
      have hagree1 : ∀ cl ∈ rest, ∀ l ∈ cl, b1 l.var = a l.var := by
        intro cl hlc l hl
        exact hag1 _ (hyp cl (by simp [hlc]) l hl)
      have hall1 : evalCNF b1 rest = true := by
        rw [evalCNF_congr rest hagree1]
        exact hall
      have hyp2 : ∀ c' ∈ rest, ∀ l ∈ c', l.var < (splitChain n c).2 := by
        intro c' hc' l hl
        exact Nat.lt_of_lt_of_le (hyp c' (by simp [hc']) l hl) (splitChain_snd_ge n c)
      obtain ⟨b2, h2ag, hall2⟩ := toCNF3_forward b1 (splitChain n c).2 rest hyp2 hall1
      have hc1 : evalCNF b1 (splitChain n c).1 = true := List.all_eq_true.mpr hchain
      have hup := splitChain_vars_lt n c hcp
      have hagree2 : ∀ cl ∈ (splitChain n c).1, ∀ l ∈ cl, b2 l.var = b1 l.var := by
        intro cl hlc l hl
        exact h2ag _ (hup _ (mem_varsCNF.mpr ⟨cl, hlc, l, hl, rfl⟩))
      have hc1' : evalCNF b2 (splitChain n c).1 = true := by
        rw [evalCNF_congr _ hagree2]
        exact hc1
      have hagree3 : ∀ v, v < n → b2 v = a v := by
        intro v hv
        rw [h2ag v (Nat.lt_of_lt_of_le hv (splitChain_snd_ge n c))]
        exact hag1 v hv
      exact ⟨b2, hagree3, by
        rw [toCNF3_cons, evalCNF_append, hc1', hall2]
        rfl⟩

-- ─────────── 15. 核心定理：SAT ≡ 3-CNF 轉換的等可滿足性 ───────────

/-- 核心定理：任意 CNF `f` 可滿足，若且唯若其 3-CNF 轉換 `to3CNF f` 可滿足。 -/
theorem sat_to3CNF : ∀ f : CNF, Satisfiable f ↔ Satisfiable (to3CNF f) := by
  intro f
  refine ⟨?_, sat_to3CNF_backward f⟩
  rintro ⟨a, ha⟩
  have hvar : ∀ c ∈ f, ∀ l ∈ c, l.var < maxVar f + 1 := by
    intro c hc l hl
    exact Nat.lt_succ_of_le (maxVar_ge hc hl)
  obtain ⟨b, _, hb⟩ := toCNF3_forward a (maxVar f + 1) f hvar ha
  exact ⟨b, hb⟩

end PNPFrontier
