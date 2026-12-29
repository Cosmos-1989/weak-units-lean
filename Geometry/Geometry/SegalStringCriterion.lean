module
public import Geometry.ObjectStringCriterion
public import WeakUnits.InnerStringModels
public import WeakUnits.SegalStringMaps

@[expose] public section

/-! # Testing the total maps by the base and the degree one fibre maps -/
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

local instance modelForSegalStringCriterion : ModelCategory SSet.{0} := model
variable {P : Inner C}

theorem edge_fibres {M N : Bundle C} (s : IsBundle P M) (t : IsBundle P N) (f : M.Hom N) :
    (Pasting.HEquiv f.base ∧ ∀ (z : Points (Bundle.objects M) 1 0) x,
      Pasting.HEquiv (f.atVertex (1,x) z)) ↔
    Pasting.HEquiv f.base ∧ ∀ i, WeakEquivalence (arrow (f.val.val i)) :=
  (bundle_edge_test s t f).symm.trans ((Bundle.weak_iff f).trans (string_fibres f))

open Theta.Positive.Rect.Algebra.Diagram in
theorem edge_values {M N : Theta.Positive.Rect.Algebra.Diagram C}
    (s : IsAlgebra P M) (t : IsAlgebra P N) (f : M.Hom N) :
    (Pasting.HEquiv f.base ∧ ∀ (z : Points (objects M) 1 0) x,
      Pasting.HEquiv (f.val.val (cell M z x))) ↔
    Pasting.HEquiv f.base ∧ ∀ i,
      WeakEquivalence (arrow (((Theta.Positive.Rect.Algebra.total C).map f).val.val i)) :=
  (algebra_edge_test s t f).symm.trans ((vertex_test f).trans (string_values f))

end Sections
end
end WeakUnits.Geometry.KanQuillen
