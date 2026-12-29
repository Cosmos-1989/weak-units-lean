module
public import Geometry.LabelledFamilyCriterion
public import WeakUnits.StringVertexTest
public import WeakUnits.StringFibreIdentification

@[expose] public section

/-! # Kan–Quillen weak maps on the total spaces of object strings -/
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

local instance modelForObjectStringCriterion : ModelCategory SSet.{0} := model

theorem preserves_tuples (C : Theta.Cat) : Preserves (tuples C) := by
  intro S T f h i
  exact (Pasting.weakMap_iff _).mpr
    (Pasting.KanTest.of_equiv (power_equiv (S := S) (T := T) h i.1))

theorem string_fibres {M N : Bundle C} (f : M.Hom N) :
    (Pasting.HEquiv f.base ∧ (Bundle.induced f).Weak) ↔
      Pasting.HEquiv f.base ∧ ∀ i, WeakEquivalence (arrow (f.val.val i)) :=
  (Bundle.weak_iff f).symm.trans ((family_test (preserves_tuples C) f).trans
    (and_congr_right fun _ => forall_congr' fun _ => (weak_arrow _).symm))

theorem string_values {M N : Theta.Positive.Rect.Algebra.Diagram C} (f : M.Hom N) :
    (Pasting.HEquiv f.base ∧ (Theta.Positive.Rect.Algebra.Diagram.induced f 0).Weak) ↔
      Pasting.HEquiv f.base ∧ ∀ i,
        WeakEquivalence (arrow (((Theta.Positive.Rect.Algebra.total C).map f).val.val i)) :=
  (Theta.Positive.Rect.Algebra.Diagram.vertex_test f).symm.trans
    (labelled_iff (preserves_tuples C) f)

end Sections
end
end WeakUnits.Geometry.KanQuillen
