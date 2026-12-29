module
public import Geometry.IndexedFamilyCriterion
public import WeakUnits.LabelledSystemLocalization

@[expose] public section

/-! # Weak equivalences on the full category of simplex labels -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForLabelledFamilyCriterion : ModelCategory SSet.{0} := model
open Theta.Bisimplex.Total.Families
variable {C : Theta.Cat} {J : Ordinary.Relative.{1,0}} {D : Bases J C}

theorem labelled_iff (h : Preserves D) {M N : Labels.System D} (f : M.Hom N) :
    Labels.System.Weak f ↔ J.weak f.base ∧
      ∀ i, WeakEquivalence (arrow (((Labels.familyOf D).map f).val.val i)) :=
  (Labels.System.induced_iff f).symm.trans (local_iff h f.induced)

theorem family_values (h : Preserves D) {M N : Family D} (f : M.Hom N) :
    (Labels.labelled D).weak ((Labels.valuesOf D).map f) ↔
      J.weak f.base ∧ ∀ i, WeakEquivalence (arrow (f.val.val i)) :=
  (Labels.read_iff ((sectionsOf D).map f)).trans (sections_test_all h f)

end Sections
end
end WeakUnits.Geometry.KanQuillen
