module
public import Geometry.SiteNerveResolution

@[expose] public section

/-! # Derived restriction and right Kan extension on presheaf quasicategories -/
namespace WeakUnits.Geometry.Sites.SiteKan.Quasi
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Categories (Base)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)
open WeakUnits.Geometry.Localization.Derived (Preserves descend raw)
open scoped WeakUnits.Geometry.Sites.PureAmbient
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
abbrev restrictDiagram := lift (Sites.Right.restrictDiagram L)

abbrev strictRan := lift (Sites.Right.standard L)

theorem restricts : Preserves (restrictDiagram L) :=
  preserves _ (fun {_ _} f => restrict_weak L f)

theorem computes : Preserves (resolve V ⋙ strictRan L) :=
  preserves (computed L) (fun {_ _} f => right_weak L f)

theorem stable (x : Base (presheaves V)) :
    Categories.weak (presheaves W)
      ((strictRan L).map ((resolveUnit V).app ((resolve V).obj x))) :=
  (weak_iff _).mp (Sites.Right.standard_weak L _ (resolves ((Inert.resolve V).obj x.val))
    (Inert.resolved _) (Inert.resolved _))

def restriction : quasi (presheaves W) ⟶ quasi (presheaves V) :=
  descend _ (restricts L)

def ran : quasi (presheaves V) ⟶ quasi (presheaves W) :=
  descend _ (computes L)

theorem restrict_derived : Geometry.Localization.Derived.Left (restrictDiagram L) (restriction L) :=
  Geometry.Localization.Derived.left _ (restricts L)

/-- Injective resolution computes the absolute right derived functor of
right Kan extension at the level of the simplicial localizations. -/
theorem ran_derived : Geometry.Localization.Derived.Right (resolveUnit V) (strictRan L) (ran L) :=
  Geometry.Localization.Derived.right (resolveUnit V) unit_weak _ (computes L) (stable L)

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
