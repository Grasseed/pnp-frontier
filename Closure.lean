import Core

/-!
# Closure —— P 對補集封閉、P ⊆ NP ∩ coNP、P = NP ⟹ NP = coNP
-/

namespace PNPFrontier

-- ─────────── Bool / Nat 工具 ───────────

theorem bool_split (b : Bool) : (b = true ∧ b ≠ false) ∨ (b = false ∧ b ≠ true) := by
  cases b <;> simp

theorem nat_beq_self (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

theorem nat_beq_iff (m n : Nat) : (m == n) = true ↔ m = n := by
  induction m generalizing n with
  | zero => cases n <;> simp
  | succ m ih => cases n <;> simp [ih]

-- ─────────── 狀態位移與補集機構造 ───────────

def upState (q : Nat) : Nat := Nat.succ (Nat.succ q)

def liftCfg (c : Config) : Config :=
  { q := upState c.q, x := c.x, y := c.y, w := c.w }

def mapTrans (tr : Trans) : Trans :=
  { q := upState tr.q, q' := upState tr.q', a := tr.a, b := tr.b, d := tr.d,
    mx := tr.mx, my := tr.my, mw := tr.mw, wd := tr.wd }

def mapProg (p : Program) : Program := p.map mapTrans

theorem enabled_mapTrans (tr c) : enabled (mapTrans tr) (liftCfg c) = enabled tr c := rfl

theorem applyTrans_mapTrans (tr c) :
    applyTrans (mapTrans tr) (liftCfg c) = liftCfg (applyTrans tr c) := rfl

theorem firstMatch_mapProg : ∀ (p : Program) (c : Config) (o : Option Trans),
    firstMatch p c = o → firstMatch (mapProg p) (liftCfg c) = o.map mapTrans
  | [], _ => fun _ h => h ▸ rfl
  | (tr :: rest), c => by
    intro o h
    show firstMatch (mapTrans tr :: mapProg rest) (liftCfg c) = Option.map mapTrans o
    cases hb : enabled tr c with
    | true =>
      rw [firstMatch_pos tr rest c hb] at h
      subst h
      exact firstMatch_pos (mapTrans tr) (mapProg rest) (liftCfg c)
        (by rw [enabled_mapTrans, hb])
    | false =>
      rw [firstMatch_neg tr rest c hb] at h
      rw [firstMatch_neg (mapTrans tr) (mapProg rest) (liftCfg c)
        (by rw [enabled_mapTrans, hb])]
      exact firstMatch_mapProg rest c o h

theorem firstMatch_mapProg' (p c) :
    firstMatch (mapProg p) (liftCfg c) = (firstMatch p c).map mapTrans :=
  firstMatch_mapProg p c _ rfl

theorem firstMatch_mapProg_none (p c) (h : firstMatch p c = none) :
    firstMatch (mapProg p) (liftCfg c) = none := by
  rw [firstMatch_mapProg', h]
  rfl

def sinkTrans (q : Nat) : Trans :=
  { q := upState q, a := none, b := none, d := none, q' := 1,
    mx := false, my := false, mw := Move.N, wd := none }

def stateSet (p : Program) : List Nat := 0 :: p.map (fun tr => tr.q')

def stateSinks (p : Program) : List Trans :=
  ((stateSet p).filter (fun q => ! (q == 1))).map sinkTrans

def initTrans : Trans :=
  { q := 0, a := none, b := none, d := none, q' := upState 0,
    mx := false, my := false, mw := Move.N, wd := none }

def complProg (p : Program) : Program := initTrans :: (mapProg p ++ stateSinks p)

def sinkCfg (c : Config) : Config :=
  if c.q == 1 then liftCfg c else { q := 1, x := c.x, y := c.y, w := c.w }

-- ─────────── firstMatch 機械引理 ───────────

theorem option_cases (o : Option Trans) : o = none ∨ (∃ tr, o = some tr) := by
  cases o with
  | none => exact Or.inl rfl
  | some tr => exact Or.inr ⟨_, rfl⟩

theorem firstMatch_some_cases {p c} (h : firstMatch p c ≠ none) :
    ∃ tr, firstMatch p c = some tr := by
  rcases option_cases (firstMatch p c) with h2 | ⟨tr, h2⟩
  · exact absurd h2 h
  · exact ⟨_, h2⟩

theorem firstMatch_none_of_all_ne : ∀ (p : Program) (c : Config),
      (∀ tr ∈ p, enabled tr c = false) → firstMatch p c = none
  | [], _, _ => fm_nil _
  | (a :: rest), c, hp => by
      rw [fm_cons, hp a List.mem_cons_self]
      exact firstMatch_none_of_all_ne rest c (fun tr htr => hp tr (List.mem_cons_of_mem a htr))

theorem firstMatch_append_of_none : ∀ (l tail : Program) (c : Config),
      firstMatch l c = none → firstMatch (l ++ tail) c = firstMatch tail c
  | [], tail, c, _ => by rw [List.nil_append]
  | (a :: rest), tail, c, h => by
      rw [fm_cons] at h
      rw [List.cons_append, fm_cons]
      cases hb : enabled a c with
      | false =>
        rw [hb] at h
        exact firstMatch_append_of_none rest tail c h
      | true =>
        rw [hb] at h
        cases h

theorem firstMatch_append_of_some : ∀ (l tail : Program) (c : Config) (tr : Trans),
      firstMatch l c = some tr → firstMatch (l ++ tail) c = some tr
  | [], _, _, _, h => by cases h
  | (a :: rest), tail, c, tr, h => by
      rw [fm_cons] at h
      rw [List.cons_append, fm_cons]
      cases hb : enabled a c with
      | false =>
        rw [hb] at h
        exact firstMatch_append_of_some rest tail c tr h
      | true =>
        rw [hb] at h
        exact h

theorem mem_of_firstMatch : ∀ (p : Program) (c : Config) (tr : Trans),
      firstMatch p c = some tr → tr ∈ p
  | [], _, _, h => by cases h
  | (a :: rest), c, tr, h => by
      rw [fm_cons] at h
      cases hb : enabled a c with
      | true =>
        rw [hb] at h
        cases h
        exact List.mem_cons_self
      | false =>
        rw [hb] at h
        exact List.mem_cons_of_mem a (mem_of_firstMatch rest c tr h)

theorem run_state_mem (p : Program) (x y) : ∀ n : Nat,
    (run p n (initConfig x y)).q ∈ stateSet p := by
  intro n
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
      rw [run, step]
      rcases option_cases (firstMatch p (run p n (initConfig x y))) with h | ⟨tr, htr⟩
      · rw [h]; exact ih
      · rw [htr]
        show tr.q' ∈ 0 :: List.map (fun tr => tr.q') p
        exact List.mem_cons_of_mem 0
          (List.mem_map_of_mem (f := fun tr => tr.q') (mem_of_firstMatch p _ tr htr))

-- ─────────── 偵測轉換與補集執行對應 ───────────

theorem enabled_sink (q c) : enabled (sinkTrans q) (liftCfg c) = (q == c.q) := by
  simp [enabled, optMatch, sinkTrans, liftCfg, upState]

theorem applyTrans_sink (q c) :
    applyTrans (sinkTrans q) (liftCfg c) = { q := 1, x := c.x, y := c.y, w := c.w } := rfl

theorem firstMatch_sink_step : ∀ (l : List Nat) (c : Config),
      c.q ∈ l →
      (match firstMatch (List.map sinkTrans l) (liftCfg c) with
       | some tr => applyTrans tr (liftCfg c)
       | none => liftCfg c)
      = { q := 1, x := c.x, y := c.y, w := c.w }
  | [], _, hm => absurd hm List.not_mem_nil
  | (a :: rest), c, hm => by
      rcases List.mem_cons.mp hm with hmid | hmr
      · subst hmid
        rw [List.map_cons, fm_cons, enabled_sink, nat_beq_self c.q]
        exact applyTrans_sink c.q c
      · cases hb : (a == c.q) with
        | true =>
          rw [List.map_cons, fm_cons, enabled_sink, hb]
          exact applyTrans_sink a c
        | false =>
          rw [List.map_cons, fm_cons, enabled_sink, hb]
          exact firstMatch_sink_step rest c hmr

theorem firstMatch_sink_none : ∀ (l : List Nat) (c : Config),
      (∀ q ∈ l, (q == c.q) = false) →
      firstMatch (List.map sinkTrans l) (liftCfg c) = none
  | [], _, _ => fm_nil _
  | (a :: rest), c, hl => by
      rw [List.map_cons, fm_cons, enabled_sink, hl a List.mem_cons_self]
      exact firstMatch_sink_none rest c (fun q hq => hl q (List.mem_cons_of_mem a hq))

theorem firstMatch_stateSinks_step (p : Program) (c)
      (hm : c.q ∈ (stateSet p).filter (fun q => ! (q == 1))) :
      (match firstMatch (stateSinks p) (liftCfg c) with
       | some tr => applyTrans tr (liftCfg c)
       | none => liftCfg c)
      = { q := 1, x := c.x, y := c.y, w := c.w } := by
  unfold stateSinks
  exact firstMatch_sink_step _ c hm

theorem stateSinks_ne_one (p : Program) :
      ∀ q ∈ (stateSet p).filter (fun q => ! (q == 1)), (q == 1) = false := by
  intro q hq
  have h2 := (List.mem_filter.mp hq).2
  cases hb : (q == 1) with
  | false => rfl
  | true => simp [hb] at h2

theorem firstMatch_stateSinks_lift_accept (p : Program) (c : Config) (hc : (c.q == 1) = true) :
      firstMatch (stateSinks p) (liftCfg c) = none := by
  have hc' : c.q = 1 := (nat_beq_iff c.q 1).mp hc
  unfold stateSinks
  refine firstMatch_sink_none _ c (fun q hq => ?_)
  rw [hc']
  exact stateSinks_ne_one p q hq

theorem enabled_initTrans_init (x y) : enabled initTrans (initConfig x y) = true := by
  simp [enabled, optMatch, initTrans, initConfig]

theorem enabled_initTrans_lift (c : Config) : enabled initTrans (liftCfg c) = false := by
  simp [enabled, optMatch, initTrans, liftCfg, upState]

theorem enabled_initTrans_cfg1 (c : Config) :
    enabled initTrans { q := 1, x := c.x, y := c.y, w := c.w } = false := by
  simp [enabled, optMatch, initTrans]

theorem step_compl_init (p : Program) (x y) :
    step (complProg p) (initConfig x y) = liftCfg (initConfig x y) := by
  unfold step complProg
  rw [fm_cons, enabled_initTrans_init]
  rfl

theorem firstMatch_mapProg_cfg1 (p : Program) (c : Config) :
    firstMatch (mapProg p) { q := 1, x := c.x, y := c.y, w := c.w } = none := by
  refine firstMatch_none_of_all_ne _ _ (fun tr htr => ?_)
  rcases List.mem_map.mp htr with ⟨tr0, _, rfl⟩
  simp [enabled, mapTrans, upState]

theorem firstMatch_stateSinks_cfg1 (p : Program) (c : Config) :
    firstMatch (stateSinks p) { q := 1, x := c.x, y := c.y, w := c.w } = none := by
  refine firstMatch_none_of_all_ne _ _ (fun tr htr => ?_)
  unfold stateSinks at htr
  rcases List.mem_map.mp htr with ⟨q0, _, rfl⟩
  simp [enabled, sinkTrans, upState]

theorem firstMatch_compl_cfg1 (p : Program) (c : Config) :
    firstMatch (complProg p) { q := 1, x := c.x, y := c.y, w := c.w } = none := by
  unfold complProg
  rw [fm_cons, enabled_initTrans_cfg1]
  rw [firstMatch_append_of_none _ _ _ (firstMatch_mapProg_cfg1 p c)]
  exact firstMatch_stateSinks_cfg1 p c

theorem step_compl_accept {p c} (h : firstMatch p c = none)
      (hm : c.q ∈ (stateSet p).filter (fun q => ! (q == 1))) :
      step (complProg p) (liftCfg c) = { q := 1, x := c.x, y := c.y, w := c.w } := by
  unfold step complProg
  rw [fm_cons, enabled_initTrans_lift]
  rw [firstMatch_append_of_none _ _ _ (firstMatch_mapProg_none p c h)]
  exact firstMatch_stateSinks_step p c hm

theorem firstMatch_compl_lift_none {p c} (h : firstMatch p c = none) (hc : (c.q == 1) = true) :
    firstMatch (complProg p) (liftCfg c) = none := by
  unfold complProg
  rw [fm_cons, enabled_initTrans_lift]
  rw [firstMatch_append_of_none _ _ _ (firstMatch_mapProg_none p c h)]
  exact firstMatch_stateSinks_lift_accept p c hc

theorem sinkCfg_stuck {p : Program} {c : Config} (h : firstMatch p c = none) :
    firstMatch (complProg p) (sinkCfg c) = none := by
  unfold sinkCfg
  cases hc : (c.q == 1) with
  | true => simp; exact firstMatch_compl_lift_none h hc
  | false => simp; exact firstMatch_compl_cfg1 p c

theorem halted_mono_run {p : Program} {x y} {k n : Nat} (hk : k ≤ n)
      (h : firstMatch p (run p k (initConfig x y)) = none) :
      firstMatch p (run p n (initConfig x y)) = none := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj, run_add, run_eq_of_halted h j]
  exact h

theorem step_compl_not_halted {p c} (h : firstMatch p c ≠ none) :
    step (complProg p) (liftCfg c) = liftCfg (step p c) := by
  rcases firstMatch_some_cases h with ⟨tr, htr⟩
  unfold step complProg
  rw [htr, fm_cons, enabled_initTrans_lift]
  have hm : firstMatch (mapProg p) (liftCfg c) = some (mapTrans tr) := by
    rw [firstMatch_mapProg', htr]; rfl
  rw [firstMatch_append_of_some _ _ _ _ hm]
  exact applyTrans_mapTrans tr c

theorem step_compl_sink_of_lift {p c} (h : firstMatch p c = none) (hm : c.q ∈ stateSet p) :
    step (complProg p) (liftCfg c) = sinkCfg c := by
  unfold sinkCfg
  cases hb : (c.q == 1) with
  | true =>
    simp
    exact step_eq_of_halted (firstMatch_compl_lift_none h hb)
  | false =>
    simp
    have hm' : c.q ∈ (stateSet p).filter (fun q => ! (q == 1)) :=
      List.mem_filter.mpr ⟨hm, by simp [hb]⟩
    exact step_compl_accept h hm'

theorem run_compl_two (p : Program) (x y) : ∀ n : Nat,
      (firstMatch p (run p n (initConfig x y)) ≠ none →
        run (complProg p) (n + 1) (initConfig x y) = liftCfg (run p n (initConfig x y)))
      ∧ (firstMatch p (run p n (initConfig x y)) = none →
        run (complProg p) (n + 2) (initConfig x y) = sinkCfg (run p n (initConfig x y)))
  | 0 => by
      constructor
      · intro _; simpa [run] using step_compl_init p x y
      · intro h
        change step (complProg p) (step (complProg p) (initConfig x y)) = sinkCfg (initConfig x y)
        rw [step_compl_init p x y]
        exact step_compl_sink_of_lift h List.mem_cons_self
  | n + 1 => by
      have ih := run_compl_two p x y n
      constructor
      · intro hn
        have hn' : firstMatch p (run p n (initConfig x y)) ≠ none := by
          intro hh; exact hn (halted_mono_run (Nat.le_succ n) hh)
        change step (complProg p) (run (complProg p) (n + 1) (initConfig x y)) =
          liftCfg (step p (run p n (initConfig x y)))
        rw [ih.1 hn', step_compl_not_halted hn']
      · intro h
        by_cases h2 : firstMatch p (run p n (initConfig x y)) = none
        · have key : run p (n + 1) (initConfig x y) = run p n (initConfig x y) := by
            rw [run, step_eq_of_halted h2]
          change step (complProg p) (run (complProg p) (n + 2) (initConfig x y)) =
            sinkCfg (run p (n + 1) (initConfig x y))
          rw [ih.2 h2, key]
          exact step_eq_of_halted (sinkCfg_stuck h2)
        · change step (complProg p)
              (step (complProg p) (run (complProg p) (n + 1) (initConfig x y))) =
            sinkCfg (run p (n + 1) (initConfig x y))
          rw [ih.1 h2, step_compl_not_halted h2]
          exact step_compl_sink_of_lift h (run_state_mem p x y (n + 1))

theorem accept_compl (c : Config) : ((sinkCfg c).q == 1) = ! (c.q == 1) := by
  unfold sinkCfg
  cases hc : (c.q == 1) with
  | true => simp [liftCfg, upState]
  | false => simp

-- ─────────── 核心封閉性定理 ───────────

theorem inP_compl : ∀ L, InP L → InP (fun x => !L x) := by
  intro L ⟨p, T, hT, h⟩
  refine ⟨complProg p, fun n => T n + 2, poly_add_const hT 2, fun x y => ?_⟩
  have hxy := h x y
  have hn : firstMatch p (run p (T (x.length + y.length)) (initConfig x y)) = none := hxy.1
  have key := (run_compl_two p x y (T (x.length + y.length))).2 hn
  show Halted (complProg p)
      (run (complProg p) (T (x.length + y.length) + 2) (initConfig x y))
      ∧ ((run (complProg p) (T (x.length + y.length) + 2) (initConfig x y)).q == 1) = !L x
  rw [key]
  exact ⟨sinkCfg_stuck hn, by rw [accept_compl, hxy.2]⟩

theorem p_subset_coNP : ∀ L, InP L → InCoNP L := fun L hL =>
  p_subset_np _ (inP_compl L hL)

theorem p_subset_np_inter_coNP : ∀ L, InP L → InNP L ∧ InCoNP L := fun L hL =>
  ⟨p_subset_np L hL, p_subset_coNP L hL⟩

theorem inCoNP_compl_iff (L : Language) : InCoNP (fun x => !L x) ↔ InNP L := by
  unfold InCoNP
  have heq : (fun x => ! !L x) = L := by
    funext x
    cases L x <;> rfl
  rw [heq]

theorem np_compl_of_p_eq_np (h : PvsNP) (L : Language) (hL : InNP L) :
    InNP (fun x => !L x) :=
  p_subset_np _ (inP_compl _ (h _ hL))

theorem np_eq_coNP_of_p_eq_np (h : PvsNP) (L : Language) : InNP L ↔ InCoNP L := by
  constructor
  · exact np_compl_of_p_eq_np h L
  · intro hco
    have h1 := np_compl_of_p_eq_np h (fun x => !L x) hco
    have heq : (fun x => ! !L x) = L := by funext x; cases L x <;> rfl
    rwa [heq] at h1

end PNPFrontier
