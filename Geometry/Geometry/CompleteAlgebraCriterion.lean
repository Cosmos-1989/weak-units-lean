module
public import Geometry.FibrewiseCompleteness
public import WeakUnits.IteratedAlgebraTheorem

@[expose] public section

/-! # The source map of equivalence arrows in simplicial sets -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}
open Theta.Positive.Rect.Algebra
open Theta.Bisimplex.Total.Families
variable {C : Theta.Cat}

local instance modelForCompleteAlgebraCriterion : ModelCategory SSet.{0} := model
open Theta.Positive.Rect.Prolong.Full (AxisComplete)
open Theta.Positive.Rect.Algebra.Diagram (resolved gather equivalences domain)

variable {P : Inner C} {X : Theta.Pre (Theta.Positive.Rect.delta C)}

theorem equivalence_source (d : CategoryObject P X) :
    WeakEquivalence (arrow (domain (CategoryObject.values d))) ↔ AxisComplete X :=
  (weak_arrow _).trans (CompleteComparison.extracted_complete_iff d)

theorem assembled_source (A : Theta.Positive.Rect.Algebra.Diagram C)
    (s : IsAlgebra P A) :
    WeakEquivalence (arrow (domain A)) ↔
      AxisComplete ((categoryOf P).obj ⟨A,s⟩).val :=
  (weak_arrow _).trans (CompleteComparison.agrees P ⟨A,s⟩).symm

theorem diagonal_comparison (A : Theta.Positive.Rect.Algebra.Diagram C)
    (m : ℕ) (x : C.Obj) :
    WeakEquivalence (arrow ((IndexedFamily.includeDiagonal A.family).val (m,x))) :=
  (weak_arrow _).mpr (IndexedFamily.include_weak A.family _)

end Sections
end
end WeakUnits.Geometry.KanQuillen
