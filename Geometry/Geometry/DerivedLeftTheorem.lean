module
public import Geometry.SiteLeftAdjunction

@[expose] public section

/-! # The ordinary positive extension computes the left derived functor -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
namespace Left
variable (n : ℕ) {H K : Type*} [Category* H] [Category* K]
    (P : PositiveDiagram (site n) ⥤ H) (Q : Full (theta n) ⥤ K)
    [P.IsLocalization (weak (site n))] [Q.IsLocalization (pointwise (theta n))]
theorem lemma_7_3 :
    (Extension.standard (site n)).PreservesMonomorphisms ∧
    (lan (Forms.thetaForms n) P Q).IsLeftDerivedFunctor
      (lanIso (Forms.thetaForms n) P Q).hom (weak (site n)) ∧
    (∀ (F : PositiveDiagram (site n)) i,
      Fibrewise.Universal (Extension.component (Forms.thetaForms n) F i)) ∧
    ∀ X, (adj (Forms.thetaForms n) P Q).unit.app (P.obj X) ≫
      (restriction P Q).map ((lanIso (Forms.thetaForms n) P Q).hom.app X) ≫
        (restrictionIso P Q).hom.app ((Extension.standard (site n)).obj X) =
      P.map (Extension.standardUnit X) :=
  ⟨Extension.preserves (Forms.thetaForms n),derived _ _ _,
    Extension.compare (Forms.thetaForms n),derived_unit _ _ _⟩

end Left
end
end WeakUnits.Geometry.Sites.SiteKan
