module
public import Geometry.EnrichedDiagramNerve

@[expose] public section

/-! # Recover the original enrichment by a natural isomorphism with DK components -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open Enrichment.Reconstruction (fromInput toInput from_to to_from again target_weak)
open RecursiveEnrichment (unitIso)

abbrev roundTrip := (reverse 3).follow (Enrichment.Extraction.functor 3)

theorem flatten_expand : flatten.follow expand = roundTrip := by
  change (reverse 3).follow ((fromTower.follow toTower).follow (Enrichment.Extraction.functor 3)) = _
  rw [inverse]
  rfl

def restored : 𝟭 (Enriched 3) ≅ Categories.functor roundTrip.toFun :=
  NatIso.ofComponents (fun A => unitIso A)
    (fun {_ _} f => (Enrichment.Reconstruction.target 3).natural f)

theorem restore_weak (A : Enriched 3) :
    weak (Enrichment.relative 3) (restored.inv.app A) := by
  apply (Enrichment.Reconstruction.laws 3).cancel (a := again A.val) (b := A.val) (c := again A.val)
    (f := toInput A.val) (g := fromInput A.val) (target_weak _)
  change ((toInput A.val).seq (fromInput A.val)).DK
  erw [to_from]
  exact Enrichment.Reconstruction.identities 3 _

variable {A : Fin 2 → J ⥤ Enriched 3}

theorem restore_span (h : WeakSpan (fun j => A j ⋙ raw)) : WeakSpan A := by
  have d : WeakSpan (fun j => A j ⋙ Categories.functor (flatten.follow expand).toFun) :=
    h.post expand
  rw [flatten_expand] at d
  obtain ⟨M,r⟩ := d
  refine ⟨M,fun j => ?_⟩
  obtain ⟨s,v⟩ := r j
  refine ⟨s ≫ CategoryTheory.Functor.whiskerLeft (A j) restored.inv,fun x => ?_⟩
  exact (Enrichment.Reconstruction.laws 3).compose (v x) (restore_weak _)

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
