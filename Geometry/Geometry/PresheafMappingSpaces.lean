module
public import Geometry.PresheafMappingComparison
public import Geometry.LocalMappingComponents

@[expose] public section

/-! # The simplicial comparison for full subcategories of local presheaves -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {X Y : (Sites.models P.models).Obj}

def originalMap (X Y : (Sites.models P.models).Obj) :
    Tamsamani.Hom (P.raw X Y) (P.arrowSpace X Y) := (P.comparison_under_points X Y).choose

theorem originalEquivalence (X Y : (Sites.models P.models).Obj) :
    Invertible (P.originalMap X Y) := (P.comparison_under_points X Y).choose_spec.1

theorem under_points (X Y : (Sites.models P.models).Obj) :
    (P.constantArrows X Y).comp (P.originalMap X Y) =
      MG.localizedPoints (Sites.identities P.models) X Y :=
  (P.comparison_under_points X Y).choose_spec.2.1

def mapToHomSpace (X Y : (Sites.models P.models).Obj) :
    Large.lifted (P.raw X Y) ⟶ HomSpace (C := Sites.models P.models) X Y :=
  Large.induced ((leave _).comp (P.originalMap X Y))

theorem original_maps (X Y : (Sites.models P.models).Obj) :
    Detected (P.mapToHomSpace X Y) := by
  have l : Invertible (leave (P.raw X Y)) := ⟨enter _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect (l.comp (P.originalEquivalence X Y))

theorem original_point (f : (Sites.models P.models).Hom X Y) :
    (P.mapToHomSpace X Y).app (op ⦋0⦌) (ULift.up (vertices X.obj Y.obj f.hom)) =
      (MG.localizedPoints (Sites.identities P.models) X Y).app (p := ()) (k := 0) f :=
  app_eq (n := 0) (p := ()) (k := 0) (P.under_points X Y) f

theorem original_simplicial_set (X Y : (Sites.models P.models).Obj) :
    Large.nerve (P.raw X Y) = Mapping X.obj Y.obj := rfl

theorem raised_simplicial_set (X Y : (Sites.models P.models).Obj) :
    Large.lifted (P.raw X Y) = Mapping X.obj Y.obj ⋙ CategoryTheory.uliftFunctor.{1,0} := rfl

end
end WeakUnits.Geometry.Sites.Presented
