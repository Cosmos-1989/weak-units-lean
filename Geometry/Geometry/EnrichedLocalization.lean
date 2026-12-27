module
public import Geometry.EnrichedPresentation
public import WeakUnits.PresentationExtension

@[expose] public section

/-! # The localization comparison and its map on every fixed arrow fibre -/

namespace WeakUnits.Geometry.Localization.Enrichment
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Rezk.Kan.Enriched (strings liftOrdinary atDegree)
open Theta.Positive (Theory Related)
open Theta.Positive.Rect.Multi (diagrams)
open SSet.HomotopyCategory (mk homMk)
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {Z : Tamsamani.Space.{1} 1}
    {X Y : (diagrams M).Obj}

abbrev original (M : Theta.Pre C → Prop) := CSS.presentation (diagrams M)

def compare (P : Theory M) : Tamsamani.Hom (original M) (completion M) :=
  MG.comparisonMap (Theory.model_ids M) (presents P)

theorem square (P : Theory M) :
    (MG.localize (Theory.model_ids M)).comp (compare P) = embed M :=
  MG.comparison_square _ _

theorem equivalence (P : Theory M) : Invertible (compare P) :=
  MG.comparison_equivalence _ _

theorem dk (P : Theory M) : MG.DK (compare P) :=
  MG.dk (CSS.isComplete _) (CSS.complete _) (equivalence P)

def vertex (X : (diagrams M).Obj) : MG.Object (completion M) :=
  (CSS.unit (Enriched.strings M)).app (Enriched.vertex X)

abbrev completedMaps (X Y : (diagrams M).Obj) :=
  MG.fixedHom (completion M) (vertex X) (vertex Y)

def onMaps (P : Theory M) (X Y : (diagrams M).Obj) :
    Tamsamani.Hom (MG.maps (Theory.model_ids M) X Y) (completedMaps X Y) :=
  MG.atObjects (Theory.model_ids M) (presents P) X Y

theorem onMaps_equivalence (P : Theory M) (X Y : (diagrams M).Obj) :
    Invertible (onMaps P X Y) :=
  MG.atObjects_equivalence _ _ X Y

theorem on_segment (P : Theory M) (f : (diagrams M).Hom X Y) :
    (compare P).app (p := MG.edge) (k := 0)
      ((MG.localize (Theory.model_ids M)).app (MG.segment (A := diagrams M) f)) =
      (CSS.unit (Enriched.strings M)).app (p := MG.edge) (k := 0)
        ((Enriched.arrow X Y).app (p := ()) (k := 0) f.plain).val := by
  refine (app_eq (square P) _).trans ?_
  exact congrArg ((CSS.unit _).app (p := MG.edge) (k := 0))
    (MG.segment_natural (Theta.Positive.Parameters.enter M (Pasting.simplex 0)) f 0)

theorem completeTheta (n : ℕ) :
    MG.Presents (embed (Theta.Positive.Rect.Multi.all n).contains) :=
  presents (Theory.complete n)

theorem truncatedTheta (n : ℕ) :
    MG.Presents (embed (Theta.Positive.Rect.Multi.truncated n).contains) :=
  presents (Theory.truncated n)

end
end WeakUnits.Geometry.Localization.Enrichment
