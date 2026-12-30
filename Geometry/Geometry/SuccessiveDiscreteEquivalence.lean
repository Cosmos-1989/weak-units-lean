module
public import Geometry.SuccessiveGeometricEquivalence

@[expose] public section

/-! # Discretization retains the exact chosen images of the enriched objects and functors -/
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
open Cells.Native.Globular.Realized (toDiscrete discrete_equivalence)
namespace Discrete
variable {P : presentations 3} (M : Assigned P) (h : ByLabels M) {A B : Input 3}

def toSets := (exactLift M h).sent.comp (CSS.induced toDiscrete)

theorem object_value (A : Input 3) :
    (toSets M h).app (MG.objectOf (enrichedIds 3) A) =
      MG.objectOf (MG.tam_ids 4) (toDiscrete.obj (value P A)) :=
  (congrArg (fun x => (CSS.induced toDiscrete).app (p := MG.obj) (k := 0) x)
    ((exactLift M h).on_objects A)).trans (MG.on_objects _ _ _ _)

theorem arrow_value (F : Strict A B) :
    (toSets M h).app (p := MG.edge) (k := 0) (point (enrichedIds 3) (a := A) (b := B) F).val =
      (point (MG.tam_ids 4) (a := toDiscrete.obj (value P A)) (b := toDiscrete.obj (value P B))
        (toDiscrete.map (a := value P A) (b := value P B) (entry M F))).val :=
  (congrArg (fun x => (CSS.induced toDiscrete).app (p := MG.edge) (k := 0) x)
    (on_arrow M h F)).trans
      (congrArg Subtype.val (MG.action_point toDiscrete (MG.globular_ids 4)
        (MG.tam_ids 4) (x := value P A) (y := value P B) (entry M F) 0))

abbrev ordinary := (Cells.Native.Enrichment.Reconstruction.reverse 3).follow
  (Cells.Native.Globular.toSets 4)

theorem corollary_15_2 :
    Invertible (toSets M h) ∧ MG.DK (toSets M h) ∧
    Homotopic (toSets M h) (CSS.induced ordinary) ∧
    (∀ A : Input 3, (toSets M h).app (MG.objectOf (enrichedIds 3) A) =
      MG.objectOf (MG.tam_ids 4) (toDiscrete.obj (value P A))) ∧
    ∀ {A B : Input 3} (F : Strict A B),
      (toSets M h).app (p := MG.edge) (k := 0) (point (enrichedIds 3) (a := A) (b := B) F).val =
        (point (MG.tam_ids 4) (a := toDiscrete.obj (value P A)) (b := toDiscrete.obj (value P B))
          (toDiscrete.map (a := value P A) (b := value P B) (entry M F))).val := by
  have u := ((exactLift M h).invertible successiveEquivalence).comp discrete_equivalence
  refine ⟨u,MG.dk (CSS.isComplete _) (CSS.isComplete _) u,?_,object_value M h,arrow_value M h⟩
  have r := (exactLift M h).compatible.symm.post (CSS.induced toDiscrete)
  rw [← CSS.compose] at r
  exact r

end Discrete

end
end WeakUnits.Geometry.Localization.VertexTracks.Successive
