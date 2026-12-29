module
public import Geometry.ReadHornLifts

@[expose] public section

/-! # Comparison with Mathlib horns on fibrant and arbitrary bases -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}
open SSet WeakUnits.Geometry.Small
open scoped Simplicial
open Pasting (PartialMap full)
variable {X Y : Pasting.Simp} {n k : ℕ} {i : Fin (n+1)}

open SSet.modelCategoryQuillen in
abbrev HornFibration (p : K ⟶ L) := Fibration p

theorem horn_criterion (p : K ⟶ L) (k : KanComplex L) :
    Pasting.KanFibration (extract p) ↔ HornFibration p :=
  ⟨Small.fibration_of_read p, fun h =>
    Pasting.Horn.fibration (read_horn h) (Small.kan_iff.mp k)⟩

section
local instance : ModelCategory SSet.{0} := model

theorem implies_horns (p : K ⟶ L) : Fibration p → HornFibration p :=
  fun h => Small.fibration_of_read p ((fibration p).mp h)

theorem over_kan (p : K ⟶ L) (k : KanComplex L) :
    Fibration p ↔ HornFibration p := (fibration p).trans (horn_criterion p k)

theorem boundaries (p : K ⟶ L) :
    (Fibration p ∧ WeakEquivalence p) ↔ SSet.modelCategoryQuillen.I.rlp p := by
  rw [← mem_trivialFibrations_iff,trivial_right]
  exact (Small.trivial_iff p).trans (Small.boundary_iff p).symm

theorem horn_boundaries (p : K ⟶ L) (k : KanComplex L) :
    (HornFibration p ∧ Small.weak p) ↔ SSet.modelCategoryQuillen.I.rlp p := by
  rw [← over_kan p k,← weak p,boundaries]
end

end
end WeakUnits.Geometry.SingleSite
