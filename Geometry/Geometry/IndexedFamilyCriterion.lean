module
public import Geometry.VaryingFamilyTest

@[expose] public section

/-! # Weak equivalences of presheaf families versus weak equivalences of their labelled values -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForIndexedFamilyCriterion : ModelCategory SSet.{0} := model
open Theta.Bisimplex.Total.Families
variable {C : Theta.Cat} {J : Ordinary.Relative.{1,0}} {D : Bases J C}

def Preserves (D : Bases J C) : Prop :=
  ∀ {a b} (u : J.Hom a b), J.weak u → ∀ i, Pasting.WeakMap ((D.map u).val i)

theorem family_test (h : Preserves D) {M N : Family D} (f : M.Hom N) :
    Family.Weak f ↔ J.weak f.base ∧ ∀ i, Pasting.WeakMap (f.val.val i) := by
  apply and_congr_right
  intro d
  exact forall_congr' fun i =>
    (varying_weak (M.kan i) (N.kan i) _ _ (f.square i) (h f.base d i)).symm

theorem sections_test_all (h : Preserves D) {M N : Family D} (f : M.Hom N) :
    (systems D LocallyConstant).weak ((sectionsOf D).map f) ↔
      J.weak f.base ∧ ∀ i, WeakEquivalence (arrow (f.val.val i)) :=
  (Family.values_iff f).trans ((family_test h f).trans
    (and_congr_right fun _ => forall_congr' fun i => (weak_arrow (f.val.val i)).symm))

theorem indexed_iff (h : Preserves D) {M N : IndexedFamily D Ready} (f : M.Hom N) :
    IndexedFamily.Weak f ↔ J.weak f.base ∧
      ∀ i, WeakEquivalence (arrow (Theta.Bisimplex.diagMap (f.val i))) :=
  (IndexedFamily.diagonal_iff f).symm.trans ((family_test h _).trans
    (and_congr_right fun _ => forall_congr' fun _ => (weak_arrow _).symm))

theorem local_iff (h : Preserves D) {M N : IndexedFamily D LocallyConstant} (f : M.Hom N) :
    IndexedFamily.Weak f ↔ J.weak f.base ∧
      ∀ i, WeakEquivalence (arrow (((totalOf D).map f).val.val i)) :=
  (IndexedFamily.resolved_iff f).symm.trans (indexed_iff h (IndexedFamily.resolvedMap f))

end Sections
end
end WeakUnits.Geometry.KanQuillen
