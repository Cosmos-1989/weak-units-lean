module
public import Geometry.ResolvedKanWeak

@[expose] public section

/-! # Ordinary restriction and resolved right extension on localizations -/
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
theorem restrict_inverts : (weak W).IsInvertedBy (Right.restrictDiagram L ⋙ Q) :=
  fun _ _ f h => CategoryTheory.Localization.inverts Q (weak V) _ (restrict_weak L f h)

theorem ran_inverts : (weak V).IsInvertedBy (computed L ⋙ P) :=
  fun _ _ f h => CategoryTheory.Localization.inverts P (weak W) _ (right_weak L f h)

def restrict : H ⥤ K :=
  CategoryTheory.Localization.lift _ (restrict_inverts L Q) P

def ran : K ⥤ H :=
  CategoryTheory.Localization.lift _ (ran_inverts L P) Q

def restrictIso : P ⋙ restrict L P Q ≅ Right.restrictDiagram L ⋙ Q :=
  CategoryTheory.Localization.fac _ (restrict_inverts L Q) P

def ranIso : Q ⋙ ran L P Q ≅ computed L ⋙ P :=
  CategoryTheory.Localization.fac _ (ran_inverts L P) Q

/-- Before localization the comparison is ordinary right extension
of the injective resolution map. -/
def comparison : Right.standard L ⋙ P ⟶ Q ⋙ ran L P Q :=
  KanDerivation.shift (Inert.unit V) (Right.standard L ⋙ P) ≫ (ranIso L P Q).inv

theorem comparison_app (X : PositiveDiagram V) :
    (comparison L P Q).app X =
      P.map ((Right.standard L).map ((Inert.unit V).app X)) ≫ (ranIso L P Q).inv.app X :=
  rfl

theorem comparison_iso {X : PositiveDiagram V} (h : Inert.Injective X) :
    IsIso ((comparison L P Q).app X) := by
  have e : weak W ((Right.standard L).map ((Inert.unit V).app X)) :=
    Right.standard_weak L _ (resolves X) h (Inert.resolved X)
  have u := CategoryTheory.Localization.inverts P (weak W) _ e
  rw [comparison_app]
  infer_instance

end
end WeakUnits.Geometry.Sites.SiteKan
