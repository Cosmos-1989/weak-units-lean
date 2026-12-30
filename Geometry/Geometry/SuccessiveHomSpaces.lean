module
public import Geometry.SuccessiveExactEdges
public import Geometry.ExactRecursiveTheorem
public import WeakUnits.RelativeHomRestriction

@[expose] public section

/-! # Comparison with the actual simplicial mapping spaces between successive realizations -/
namespace WeakUnits.Geometry.Localization.VertexTracks.Successive
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open MG.Edges (Admissible Prescribes)
open Cells.Native.Enrichment renaming Category → Input, Functor → Strict
open Cells.Native.Enrichment.Reconstruction (onFunctor built)
open Cells.Native.Enrichment.Reconstruction renaming identities → enrichedIds
open Cells.Native.Enrichment.Reconstruction.Successive (presentations successive
  value Lift lift Assigned entry ByLabels preferred preferred_labels)
open Cells.Native.Globular (Display)
open Theta.Positive (Related Theory)
open Theta.Positive.Rect.Multi (truncated)
variable {n : ℕ} {A B C : Input n} {P : presentations n}
open Bisimplicial.SegalFibre (Detected)
open Cells.Native.Enrichment.Reconstruction.Successive renaming equivalence → successiveEquivalence
open MG.Edges
variable (M : Assigned P) (h : ByLabels M)
abbrev actual (P : presentations n) (A B : Input n) :=
  Enriched.asSpace ((P A).obj.maps (P B).obj)

def hom (A B : Input n) : Tamsamani.Hom (MG.maps (enrichedIds n) A B) (actual P A B) :=
  Comparison.hom (Theory.truncated (n+1)) (Enrichment.presents (Theory.truncated (n+1)))
    (exactLift M h) M (prescribes M h) A B

theorem invertible {P : presentations 3} (M : Assigned P) (h : ByLabels M) (A B : Input 3) :
    Invertible (hom M h A B) :=
  Comparison.equivalence (Theory.truncated 4) (Enrichment.presents (Theory.truncated 4))
    (exactLift M h) M (prescribes M h) successiveEquivalence A B

theorem independent (R : Assigned P) (k : ByLabels R) (A B : Input n) :
    Homotopic (hom M h A B) (hom R k A B) :=
  Comparison.independent (Theory.truncated (n+1)) (Enrichment.presents (Theory.truncated (n+1)))
    (exactLift M h) M (prescribes M h) (exactLift R k) R (prescribes R k) A B

theorem composition (A B C : Input n) :
    Homotopic ((Comparison.compose (enrichedIds n) A B C).comp (hom M h A C))
      ((prodMap (hom M h A B) (hom M h B C)).comp
        (Enriched.multiply (value P A) (value P B) (value P C))) :=
  Comparison.product (Theory.truncated (n+1)) (Enrichment.presents (Theory.truncated (n+1)))
    (exactLift M h) M (prescribes M h) A B C

theorem unit (A : Input n) :
    (hom M h A A).app (p := ()) (k := 0)
      (point (enrichedIds n) (a := A) (b := A) (Cells.Native.Enrichment.Functor.id A)) =
      (Theta.Transform.id (P A).obj).plain :=
  Comparison.unit (Theory.truncated (n+1)) (Enrichment.presents (Theory.truncated (n+1)))
    (exactLift M h) M (prescribes M h) A

end
end WeakUnits.Geometry.Localization.VertexTracks.Successive
