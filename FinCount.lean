import Core

/-!
# FinCount —— 有限決策清單與有限字串集的計數（鴿籠）

與圖靈機完全無關的純列表/數理構件，供 `OracleDiag.lean` 的對角構造使用：

1. **決策清單** `FinOr`、`valOf`（未列入清單的字串預設 `false`）、`presents`、
   `addIfAbsent`（只在未出現時加入）、`addMany`（鏈式加入）。
   核心性質 `valOf_add_safe`：**已決策字串的值在任何後續擴張下永不改变**。
2. `allStrs n`：長度恰為 n 的所有二元字串；`length_allStrs : length = 2^n`。
3. `DupFree`（自含無重複表述）、`deleteStr`（刪除一個已出現字串，長度恰減一）。
4. `count_le`（計數）與 `freshStr_exists`（鴿籠：清單大小 `< 2^n` ⇒
   存在長度 n 且未決策的字串）。
-/

namespace PNPFrontier

-- ═══════════════ 1. 決策清單 ═══════════════

abbrev FinOr := List (List Bool × Bool)

/-- 清單查詢：左到右第一個匹配；未出現則 `false`（預設答覆） -/
def valOf : FinOr → List Bool → Bool
  | [] => fun _ => false
  | ((t, b) :: r) => fun s => if _h : t = s then b else valOf r s

/-- 是否已決策（Bool 可計算版本） -/
def presents : FinOr → List Bool → Bool
  | [] => fun _ => false
  | ((t, _) :: r) => fun s => if _h : t = s then true else presents r s

theorem valOf_nil (s : List Bool) : valOf ([] : FinOr) s = false := rfl

theorem valOf_cons_eq (t b r s) (_h : t = s) : valOf ((t, b) :: r) s = b := dite_eq_left _h

theorem valOf_cons_ne (t b r s) (_h : ¬ (t = s)) : valOf ((t, b) :: r) s = valOf r s :=
  dite_eq_right _h

theorem presents_nil (s : List Bool) : presents ([] : FinOr) s = false := rfl

theorem presents_cons_head (t b r s) (h : t = s) : presents ((t, b) :: r) s = true :=
  dite_eq_left (by simpa using h)

theorem presents_cons_ne (t b r s) (h : ¬ (t = s)) : presents ((t, b) :: r) s = presents r s :=
  dite_eq_right (by simpa using h)

theorem valOf_default (cond : FinOr) (s : List Bool) (h : presents cond s = false) :
      valOf cond s = false := by
  induction cond with
  | nil => rfl
  | cons a r ih =>
      cases a with
      | mk t b =>
          by_cases heq : (t = s)
          · rw [presents_cons_head t b r s heq] at h
            rw [valOf_cons_eq t b r s heq]
            exact absurd h (by simp)
          · rw [presents_cons_ne t b r s heq] at h
            rw [valOf_cons_ne t b r s heq]
            exact ih h

/-- 僅在未出現時加入 -/
def addIfAbsent (cond : FinOr) (s : List Bool) (b : Bool) : FinOr :=
  if _h : presents cond s = true then cond else (s, b) :: cond

theorem addIfAbsent_no (cond s b) (h : presents cond s = false) :
      addIfAbsent cond s b = (s, b) :: cond := by
  unfold addIfAbsent
  rw [dite_eq_right (by simpa using h)]

theorem addIfAbsent_yes (cond s b) (h : presents cond s = true) : addIfAbsent cond s b = cond := by
  unfold addIfAbsent
  rw [dite_eq_left h]

/-- 新加入的未決字串，其值即賦值 -/
theorem valOf_addIfAbsent_new (cond s b) (h : presents cond s = false) :
      valOf (addIfAbsent cond s b) s = b := by
  rw [addIfAbsent_no cond s b h]
  show (if h' : s = s then b else valOf cond s) = b
  exact dite_eq_left rfl

/-- **穩定性核心** -/
theorem valOf_add_safe (cond s b t v) (hnop : presents cond s = false) (hval : valOf cond t = v)
      (hor : ¬ (t = s) ∨ b = false) : valOf (addIfAbsent cond s b) t = v := by
  rw [addIfAbsent_no cond s b hnop]
  show (if h : s = t then b else valOf cond t) = v
  by_cases hst : (s = t)
  · cases hst
    rw [dite_eq_left rfl]
    cases hor with
    | inl hne => exact absurd rfl hne
    | inr hb =>
        rw [hb]
        rw [← hval, valOf_default cond s hnop]
  · rw [dite_eq_right hst]
    exact hval

/-- 鏈式加入 -/
def addMany : FinOr → List (List Bool × Bool) → FinOr
  | cond, [] => cond
  | cond, (p :: rest) => addMany (addIfAbsent cond p.1 p.2) rest

theorem addMany_nil (cond : FinOr) : addMany cond [] = cond := rfl

theorem addMany_cons (cond : FinOr) (p : List Bool × Bool) (rest) :
      addMany cond (p :: rest) = addMany (addIfAbsent cond p.1 p.2) rest := rfl

theorem presents_addIfAbsent_pos (cond s b t) (ht : presents cond t = true) :
      presents (addIfAbsent cond s b) t = true := by
  unfold addIfAbsent
  by_cases hp : presents cond s = true
  · rw [dite_eq_left hp]
    exact ht
  · rw [dite_eq_right (by simpa using hp)]
    by_cases hst : (s = t)
    · cases hst
      exact presents_cons_head _ _ _ _ rfl
    · rw [presents_cons_ne s b cond t hst]
      exact ht

theorem presents_addMany_pos : ∀ (es : List (List Bool × Bool)) (cond : FinOr) (t),
      presents cond t = true → presents (addMany cond es) t = true := by
  intro es
  induction es with
  | nil =>
      intro cond t ht
      rw [addMany_nil]
      exact ht
  | cons p rest ih =>
      intro cond t ht
      rw [addMany_cons]
      exact ih (addIfAbsent cond p.1 p.2) t (presents_addIfAbsent_pos cond p.1 p.2 t ht)

-- ═══════════════ 2. 長度 n 的所有字串 ═══════════════

/-- 長度恰為 n 的所有二元字串 -/
def allStrs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => List.map (List.cons false) (allStrs n) ++ List.map (List.cons true) (allStrs n)

theorem allStrs_nil : allStrs 0 = [[]] := rfl

theorem allStrs_succ (n : Nat) :
      allStrs (n + 1) = List.map (List.cons false) (allStrs n)
        ++ List.map (List.cons true) (allStrs n) := rfl

theorem mem_allStrs_of_length : ∀ (w : List Bool) (n : Nat), List.length w = n → w ∈ allStrs n := by
  intro w
  induction w with
  | nil =>
      intro n h
      cases n with
      | zero => rw [allStrs_nil]; exact List.mem_singleton.mpr rfl
      | succ n => exact absurd h (by simp)
  | cons b w ih =>
      intro n h
      cases n with
      | zero => exact absurd h (by simp)
      | succ n =>
          rw [allStrs_succ]
          have hlt : List.length w = n := by simpa using h
          cases b with
          | false =>
              exact (List.mem_append).mpr (Or.inl (List.mem_map.mpr ⟨w, ih n hlt, rfl⟩))
          | true =>
              exact (List.mem_append).mpr (Or.inr (List.mem_map.mpr ⟨w, ih n hlt, rfl⟩))

theorem length_of_mem_allStrs : ∀ (w : List Bool) (n : Nat), w ∈ allStrs n → List.length w = n := by
  intro w
  induction w with
  | nil =>
      intro n h
      cases n with
      | zero => rfl
      | succ n =>
          rw [allStrs_succ, List.mem_append, List.mem_map, List.mem_map] at h
          rcases h with ⟨u, hu, ht⟩ | ⟨u, hu, ht⟩
          · exact absurd ht (by simp)
          · exact absurd ht (by simp)
  | cons b w ih =>
      intro n h
      cases n with
      | zero =>
          rw [allStrs_nil] at h
          exact absurd h (by simp)
      | succ n =>
          rw [allStrs_succ, List.mem_append, List.mem_map, List.mem_map] at h
          rcases h with ⟨u, hu, ht⟩ | ⟨u, hu, ht⟩
          · cases b with
            | false =>
                rw [List.cons.injEq] at ht
                rcases ht with ⟨_, rfl⟩
                rw [List.length_cons, ih n hu]
            | true => exact absurd ht (by simp)
          · cases b with
            | false => exact absurd ht (by simp)
            | true =>
                rw [List.cons.injEq] at ht
                rcases ht with ⟨_, rfl⟩
                rw [List.length_cons, ih n hu]

theorem length_allStrs : ∀ (n : Nat), (allStrs n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allStrs_succ, List.length_append, List.length_map, List.length_map, ih]
      rw [Nat.pow_succ, Nat.mul_two]

-- ═══════════════ 3. 無重複、刪除與鴿籠 ═══════════════

/-- 列表無重複（自含歸納表述）。計數只需要「被計數的一侧」無重複。 -/
inductive DupFree : List (List Bool) → Prop
  | nil : DupFree []
  | cons : ∀ (w : List Bool) (ws : List (List Bool)),
      (∀ u ∈ ws, ¬ (u = w)) → DupFree ws → DupFree (w :: ws)

theorem dupFree_tail {w ws} (h : DupFree (w :: ws)) : DupFree ws := by
  cases h with
  | cons _ _ _ htail => exact htail

theorem dupFree_head_ne {w ws} (h : DupFree (w :: ws)) : ∀ u ∈ ws, ¬ (u = w) := by
  cases h with
  | cons _ _ hnd _ => exact hnd

theorem mem_head_self {α : Type} (a : α) (l : List α) : List.Mem a (a :: l) :=
  @List.mem_cons_self α a l

theorem dupFree_map : ∀ (l : List (List Bool)) (c : Bool),
      DupFree l → DupFree (List.map (List.cons c) l) := by
  intro l c
  induction l with
  | nil =>
      intro h
      exact DupFree.nil
  | cons q qs ih =>
      intro h
      show DupFree (List.cons c q :: List.map (List.cons c) qs)
      refine DupFree.cons _ _ ?_ (ih (dupFree_tail h))
      intro u hu hcu
      rw [hcu] at hu
      rw [List.mem_map] at hu
      rcases hu with ⟨v, hv, hvq⟩
      rw [List.cons.injEq] at hvq
      rcases hvq with ⟨_, hq⟩
      exact (dupFree_head_ne h) v hv hq

theorem dupFree_append : ∀ (l₁ l₂ : List (List Bool)), DupFree l₁ → DupFree l₂ →
      (∀ x ∈ l₁, ∀ y ∈ l₂, ¬ (x = y)) → DupFree (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ h₁ h₂ hne
      exact h₂
  | cons q qs ih =>
      intro l₂ h₁ h₂ hne
      refine DupFree.cons q (qs ++ l₂) ?_ (ih l₂ (dupFree_tail h₁) h₂ ?_)
      · intro y hy hyq
        rcases (by simpa using hy : y ∈ qs ∨ y ∈ l₂) with hy' | hy'
        · exact (dupFree_head_ne h₁) y hy' hyq
        · exact hne q (mem_head_self q qs) y hy' hyq.symm
      · intro x hx y hy hxy
        exact hne x (List.mem_cons_of_mem q hx) y hy hxy

theorem dupFree_allStrs : ∀ n : Nat, DupFree (allStrs n) := by
  intro n
  induction n with
  | zero =>
      refine DupFree.cons [] [] ?_ DupFree.nil
      intro u hu
      cases hu
  | succ n ih =>
      refine dupFree_append (List.map (List.cons false) (allStrs n))
        (List.map (List.cons true) (allStrs n)) ?_ ?_ ?_
      · exact dupFree_map (allStrs n) false ih
      · exact dupFree_map (allStrs n) true ih
      · intro x hx y hy hxy
        rw [List.mem_map] at hx
        rw [List.mem_map] at hy
        rcases hx with ⟨u, hu, hux⟩
        rcases hy with ⟨v, hv, hvy⟩
        rw [← hux, ← hvy] at hxy
        cases hxy

/-- 刪除第一個等於 `s` 的元素 -/
def deleteStr : List (List Bool) → List Bool → List (List Bool)
  | [], _ => []
  | (u :: us), s => if _h : u = s then us else u :: deleteStr us s

theorem mem_deleteStr_of : ∀ (l : List (List Bool)),
      ∀ (s x : List Bool), DupFree l → x ∈ deleteStr l s → x ∈ l ∧ ¬ (x = s) := by
  intro l
  induction l with
  | nil =>
      intro s x h hmem
      cases hmem
  | cons u us ih =>
      intro s x h hmem
      rw [deleteStr] at hmem
      by_cases hus : (u = s)
      · rw [dite_eq_left hus] at hmem
        exact ⟨List.mem_cons_of_mem u hmem,
          fun heq => (dupFree_head_ne h x hmem) (heq.trans hus.symm)⟩
      · rw [dite_eq_right hus] at hmem
        rcases (List.mem_cons).mp hmem with h2 | h2
        · exact ⟨(List.mem_cons).mpr (Or.inl h2),
            fun heq => absurd (h2.symm.trans heq) hus⟩
        · have m := ih s x (dupFree_tail h) h2
          exact ⟨List.mem_cons_of_mem u m.1, m.2⟩

theorem dupFree_deleteStr : ∀ (l : List (List Bool)) (s : List Bool),
      DupFree l → DupFree (deleteStr l s) := by
  intro l
  induction l with
  | nil =>
      intro s hls
      exact hls
  | cons u us ih =>
      intro s h
      by_cases hus : (u = s)
      · rw [deleteStr, dite_eq_left hus]
        exact dupFree_tail h
      · rw [deleteStr, dite_eq_right hus]
        refine DupFree.cons u (deleteStr us s) ?_ (ih s (dupFree_tail h))
        intro x hx hxn
        exact (dupFree_head_ne h) x ((mem_deleteStr_of us s x (dupFree_tail h) hx).1) hxn

theorem length_deleteStr : ∀ (l : List (List Bool)) (s : List Bool), s ∈ l →
      (deleteStr l s).length + 1 = l.length := by
  intro l
  induction l with
  | nil =>
      intro s h
      cases h
  | cons u us ih =>
      intro s hls
      rcases (List.mem_cons).mp hls with h2 | h2
      · subst h2
        rw [deleteStr]
        by_cases hus : (s = s)
        · rw [dite_eq_left hus]
          rfl
        · exact absurd rfl hus
      · by_cases hus : (u = s)
        · rw [deleteStr, dite_eq_left hus]
          rfl
        · rw [deleteStr, dite_eq_right hus]
          show (deleteStr us s).length + 1 + 1 = us.length + 1
          rw [ih s h2]

theorem list_eq_nil_of : ∀ {α : Type} (l : List α), (∀ a : α, ¬ (a ∈ l)) → l = [] := by
  intro α l
  induction l with
  | nil => intro h; rfl
  | cons a as ih => intro h; exact absurd (mem_head_self a as) (h a)

/-- 計數引理：無重複列表 `l` 的每個元素都屬於 `qs` ⇒ `l.length ≤ qs.length` -/
theorem count_le_mem : ∀ (qs : List (List Bool)) (l : List (List Bool)), DupFree l →
      (∀ w ∈ l, w ∈ qs) → l.length ≤ qs.length := by
  intro qs
  induction qs with
  | nil =>
      intro l hnd hall
      have hcontra : ∀ a : List Bool, ¬ (a ∈ l) := by
        intro a ha
        cases hall a ha
      have hnil : l = [] := list_eq_nil_of l hcontra
      rw [hnil, List.length_nil]
      exact Nat.zero_le _
  | cons t rs ih =>
      intro l hnd hall
      by_cases hmem : (t ∈ l)
      · have hne1 : ∀ x : List Bool, x ∈ deleteStr l t → ¬ (x = t) := by
          intro x hx
          exact (mem_deleteStr_of l t x hnd hx).2
        have hsub : (deleteStr l t).length ≤ rs.length :=
          ih (deleteStr l t) (dupFree_deleteStr l t hnd) (fun x hx => by
            rcases (List.mem_cons).mp (hall x ((mem_deleteStr_of l t x hnd hx).1)) with h2 | h2
            · exact absurd h2 (hne1 x hx)
            · exact h2)
        have hlen := length_deleteStr l t hmem
        exact show l.length ≤ rs.length + 1 from
          Nat.le_trans (Nat.le_of_eq hlen.symm) (Nat.succ_le_succ hsub)
      · have hall' : ∀ w ∈ l, w ∈ rs := by
          intro w hw
          rcases (List.mem_cons).mp (hall w hw) with h2 | h2
          · exact absurd (h2 ▸ hw) hmem
          · exact h2
        have := ih l hnd hall'
        exact Nat.le_trans this (Nat.le_add_right _ _)

/-- **鴿籠**：`qs.length < 2^n` ⇒ 存在長度恰為 n 且不在 `qs` 中的字串 -/
theorem exists_not_mem_of_len_lt : ∀ (qs : List (List Bool)) (n : Nat), qs.length < 2 ^ n →
      ∃ w : List Bool, List.length w = n ∧ ¬ (w ∈ qs) := by
  intro qs n hlt
  refine Classical.byContradiction ?_
  intro hcon
  have hall : ∀ w ∈ allStrs n, w ∈ qs := by
    intro w hw
    refine Classical.byContradiction ?_
    intro hp
    exact absurd ⟨w, length_of_mem_allStrs w n hw, hp⟩ hcon
  have hcard := count_le_mem qs (allStrs n) (dupFree_allStrs n) hall
  rw [length_allStrs n] at hcard
  exact absurd hcard (by omega)

end PNPFrontier
