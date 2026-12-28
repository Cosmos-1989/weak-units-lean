module
public import Geometry.LocalizedRepresentatives
public import Geometry.LocalizedLabellings
public import Geometry.RecognitionEvaluation

@[expose] public section

/-! # Boundary tests for arbitrary morphisms in the localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post


open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

namespace StrictLabels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Enriched (asSpace)
open Enriched.Labels (valid positive pureSite rectangles)
open SegalFibre (Detected detect)


open Recognition.Rectangular (CoherentLabel Covered single)
open RecognitionTest (admissible ofMap)
variable {A B : Globular.Model 4} (z : (HomSpace (C := Globular.source 4) A B) _⦋0⦌)

def representative : Transform (A.val.real .unit) (target B) :=
  Sites.readMap (Representative.chosen (topTheta 4) (Sites.realize 4) z)

def label : CoherentLabel A.val (target B) :=
  ((toRect A B).app (p := ()) (k := 0) z).val

theorem compatible : ofMap (T := A.val) (representative z) = label z := by
  have h : (representative z).plain = (toRealized A B).app (p := ()) (k := 0) z :=
    Representative.vertex (topTheta 4) (Sites.realize 4) z
  let d := (Realization.project (marks A) (target B)).thenMap
    (Disks.comparison (marks A) (target B))
  change (d.app (representative z).plain).val =
    (d.app ((toRealized A B).app (p := ()) (k := 0) z)).val
  rw [h]

theorem iso_pointwise :
    IsIso (quasiHom (C := Globular.source 4) A B (π₀.mk z)) ↔
      Realization.Pointwise (representative z) := by
  refine (Representative.iso (topTheta 4) (Sites.realize 4) z
    Sites.theorem_1_2.diagrams.localized.higher.ordinary).trans ?_
  exact Sites.pointwise_fibrant (Representative.chosen (topTheta 4) (Sites.realize 4) z)
    ((Sites.realize 4).obj A).property.1.1 ((Sites.realize 4).obj B).property.1.1

theorem iso_label :
    IsIso (quasiHom (C := Globular.source 4) A B (π₀.mk z)) ↔ admissible (label z) := by
  let j := representative z
  have k : Outer.CompleteSegal (target B) := B.val.complete .unit
  have h := RecognitionTest.preimage A.property k (Globular.top B) (WeakUnits.Geometry.vertex _ j.plain)
  rw [RecognitionTest.evaluation_vertex,RecognitionTest.at_label k,compatible] at h
  exact (iso_pointwise z).trans
    ((RecognitionTest.equivalences_iff _ (j := j) (Joined.refl _)).symm.trans h)

theorem boundary_criterion :
    IsIso (quasiHom (C := Globular.source 4) A B (π₀.mk z)) ↔ Covered (single (label z)) :=
  (iso_label z).trans (RecognitionTest.admissible_iff _)

end StrictLabels
end
end WeakUnits.Geometry.Localization
