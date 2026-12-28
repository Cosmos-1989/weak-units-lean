module
public import Geometry.OriginalMappingSpaces
public import Geometry.PresentedComparison
public import Geometry.PresheafResults
public import WeakUnits.LocalizedPointTransport

@[expose] public section

/-! # Mapping complexes out of the actual Mathlib full subcategory -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected detect)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {X Y : (Sites.models P.models).Obj}

abbrev raw (X Y : (Sites.models P.models).Obj) :=
  Enriched.asSpace ((read X.obj).maps (read Y.obj))

def constantArrows (X Y : (Sites.models P.models).Obj) :
    Tamsamani.Hom (Tamsamani.Zero.pointwise ((Sites.models P.models).Hom X Y)) (P.raw X Y) where
  app {_ k} f := Parameters.const (Pasting.simplex k) (readMap f.hom)
  nat _ _ _ := rfl

theorem constant_mono (X Y : (Sites.models P.models).Obj) :
    Rezk.Kan.Mono (P.constantArrows X Y) := by
  intro p k a b e
  have u := Enriched.plain_mono (M := P.condition) (P.agrees.parse.obj X)
    (P.agrees.parse.obj Y) p k (a₁ := P.agrees.parse.map a) (a₂ := P.agrees.parse.map b) e
  exact ObjectProperty.hom_ext _ (read_injective u)

theorem parse_equivalence : MG.Equivalence P.agrees.parse :=
  (P.agrees.reverse.localize_both (Sites.laws _) (Theory.model_laws P.condition)
    (Sites.identities _) (Theory.model_ids P.condition)).infinity

abbrev arrowSpace (X Y : (Sites.models P.models).Obj) := MG.maps (Sites.identities P.models) X Y

theorem comparison_under_points (X Y : (Sites.models P.models).Obj) :
    ∃ b : Tamsamani.Hom (P.raw X Y) (P.arrowSpace X Y), Invertible b ∧
      (P.constantArrows X Y).comp b = MG.localizedPoints (Sites.identities P.models) X Y ∧
      Homotopic (b.comp (MG.action P.agrees.parse (Sites.identities P.models)
        (Theory.model_ids P.condition) X Y))
        (Enriched.direct P.theory (presents P.theory) (P.agrees.parse.obj X) (P.agrees.parse.obj Y)) := by
  refine MG.lift_comparison _ _ P.parse_equivalence _ (P.constant_mono X Y) _
    (Enriched.direct_equivalence P.theory (presents P.theory) _ _) ?_
  intro k f
  exact app_eq (n := 0) (p := ()) (k := k)
    (Enriched.relative_triangle P.theory (presents P.theory) (P.agrees.parse.obj X)
      (P.agrees.parse.obj Y)).choose_spec.2.1 (P.agrees.parse.map f)

end
end WeakUnits.Geometry.Sites.Presented
