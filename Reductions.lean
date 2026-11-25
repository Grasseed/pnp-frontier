import Core
import Closure

/-!
# Reductions —— 多項式時間歸約（Many-one Reductions）與 NP-完全性

本模組定義多項式時間可計算轉換介面 `PolyMap`、多項式歸約 `PolyReduces`、
`NPHard`、`NPComplete`，並無 `sorry` 完整證明：
* `polyReduces_refl` / `polyReduces_trans`
* `inP_of_polyReduces` / `inNP_of_polyReduces`
* `npHard_of_polyReduces`
* `p_eq_np_of_npComplete_inP`（若存在任一 NP-Complete 問題落入 P，則 P = NP）
* `p_eq_np_iff_npComplete_inP`
-/

namespace PNPFrontier

structure PolyMap where
  f : List Bool → List Bool
  lenBound : Nat → Nat
  poly_len : Poly lenBound
  len_mono : ∀ m n, m ≤ n → lenBound m ≤ lenBound n
  len_le : ∀ x, (f x).length ≤ lenBound x.length
  pullback_inP : ∀ L, InP L → InP (fun x => L (f x))
  pullback_inNP : ∀ L, InNP L → InNP (fun x => L (f x))

def PolyMap.id : PolyMap where
  f := fun x => x
  lenBound := fun n => n
  poly_len := ⟨1, 1, fun n => by simp⟩
  len_mono := fun _ _ h => h
  len_le := fun _ => Nat.le_refl _
  pullback_inP := fun _ h => h
  pullback_inNP := fun _ h => h

def PolyMap.comp (g f : PolyMap) : PolyMap where
  f := fun x => g.f (f.f x)
  lenBound := fun n => g.lenBound (f.lenBound n)
  poly_len := poly_comp g.poly_len f.poly_len
  len_mono := fun _ _ h => g.len_mono _ _ (f.len_mono _ _ h)
  len_le := fun x => Nat.le_trans (g.len_le (f.f x)) (g.len_mono _ _ (f.len_le x))
  pullback_inP := fun L hL => f.pullback_inP _ (g.pullback_inP L hL)
  pullback_inNP := fun L hL => f.pullback_inNP _ (g.pullback_inNP L hL)

/-- 多項式時間 many-one 歸約：`A ≤p B` -/
def PolyReduces (A B : Language) : Prop :=
  ∃ m : PolyMap, ∀ x, A x = B (m.f x)

def NPHard (B : Language) : Prop :=
  ∀ A, InNP A → PolyReduces A B

def NPComplete (B : Language) : Prop :=
  InNP B ∧ NPHard B

theorem polyReduces_refl (L : Language) : PolyReduces L L :=
  ⟨PolyMap.id, fun _ => rfl⟩

theorem polyReduces_trans {A B C : Language}
    (hab : PolyReduces A B) (hbc : PolyReduces B C) : PolyReduces A C := by
  obtain ⟨m1, hm1⟩ := hab
  obtain ⟨m2, hm2⟩ := hbc
  refine ⟨PolyMap.comp m2 m1, fun x => ?_⟩
  rw [hm1 x, hm2 (m1.f x)]
  rfl

theorem inP_of_polyReduces {A B : Language} (hr : PolyReduces A B) (hB : InP B) : InP A := by
  obtain ⟨m, hm⟩ := hr
  have h1 : InP (fun x => B (m.f x)) := m.pullback_inP B hB
  have heq : (fun x => B (m.f x)) = A := funext fun x => (hm x).symm
  rwa [heq] at h1

theorem inNP_of_polyReduces {A B : Language} (hr : PolyReduces A B) (hB : InNP B) : InNP A := by
  obtain ⟨m, hm⟩ := hr
  have h1 : InNP (fun x => B (m.f x)) := m.pullback_inNP B hB
  have heq : (fun x => B (m.f x)) = A := funext fun x => (hm x).symm
  rwa [heq] at h1

theorem npHard_of_polyReduces {A B : Language} (hA : NPHard A) (hr : PolyReduces A B) :
    NPHard B := fun X hX => polyReduces_trans (hA X hX) hr

/-- 核心教科書定理：只要任意一個 NP-Complete 問題落入 P，則 P = NP -/
theorem p_eq_np_of_npComplete_inP (B : Language) (hNPC : NPComplete B) (hBP : InP B) : PvsNP := by
  intro L hL
  exact inP_of_polyReduces (hNPC.2 L hL) hBP

theorem p_eq_np_iff_npComplete_inP (B : Language) (hNPC : NPComplete B) :
    PvsNP ↔ InP B := by
  constructor
  · intro h
    exact h B hNPC.1
  · exact p_eq_np_of_npComplete_inP B hNPC

end PNPFrontier
