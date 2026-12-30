module
public import Geometry.RightExtensionTranspose

@[expose] public section

/-! # The comparison maps represent the actual derived unit -/
namespace WeakUnits.Geometry.Sites.SiteKan
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
    {H K : Type*} [Category* H] [Category* K]
    (P : PositiveDiagram W ⥤ H) (Q : PositiveDiagram V ⥤ K)
    [P.IsLocalization (weak W)] [Q.IsLocalization (weak V)]
/-- The density comparison before localization represents the unit
of the absolute derived adjunction, with both comparison isomorphisms. -/
theorem derived_unit (X : PositiveDiagram W) :
    (adj L P Q).unit.app (P.obj X) ≫ (ran L P Q).map ((restrictIso L P Q).hom.app X) ≫
      (ranIso L P Q).hom.app ((Right.restrictDiagram L).obj X) =
        P.map (mapToRan L X) := by
  rw [← Category.assoc,unit_app,comparison_app,Category.assoc,Category.assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id,← P.map_comp,transpose_unit]

theorem component_invertible (X : PositiveDiagram W) (h : Right.satisfies L X) :
    IsIso ((adj L P Q).unit.app (P.obj X)) := by
  have a : IsIso (P.map (mapToRan L X)) :=
    CategoryTheory.Localization.inverts P (weak W) _ h
  have h' := derived_unit L P Q X
  exact IsIso.of_isIso_fac_right h'

theorem dense_is_iso (X : PositiveDiagram W) (h : Right.Computation L X) :
    IsIso ((adj L P Q).unit.app (P.obj X)) :=
  component_invertible L P Q X h.comparison

end
end WeakUnits.Geometry.Sites.SiteKan
