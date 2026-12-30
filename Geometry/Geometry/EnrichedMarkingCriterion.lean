module
public import Geometry.CompletedEnrichedTruncation
public import WeakUnits.EnrichedMapExtension

@[expose] public section

/-! # Outer marking by a map of enrichments is detected by isomorphisms in the truncation -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
open Enrichment.Actions (onCategory truncation)
open Categories (Object)
open Enrichment (Multiplicative)
variable (F : Multiplicative A B)
def endomorphism (x : A.O) :
    (⟨F.obj x⟩ : Truncation B) ⟶ (⟨F.obj x⟩ : Truncation B) := F.image x

theorem image_idempotent (x : A.O) :
    endomorphism F x ≫ endomorphism F x = endomorphism F x :=
  F.idempotent x

theorem invertible_iff (x : A.O) :
    IsIso (endomorphism F x) ↔ F.image x = Enrichment.Actions.identity B (F.obj x) := by
  change _ ↔ endomorphism F x = 𝟙 _
  constructor
  · intro e
    apply (cancel_mono (endomorphism F x)).mp
    rw [image_idempotent,Category.id_comp]
  intro e
  rw [e]
  infer_instance

theorem outer_markings : F.Preserves ↔ ∀ x, IsIso (endomorphism F x) :=
  F.criterion.trans (forall_congr' fun x => (invertible_iff F x).symm)

theorem extension : (∀ x, IsIso (endomorphism F x)) ↔
    ∃! f : Enrichment.Functor A B, Enrichment.forget f = F := by
  rw [← outer_markings,F.lifts]
  rfl

theorem automatic (h : ∀ x,
    pointwise (theta n) (send (marked (F.arr x x)))) :
    ∃! f : Enrichment.Functor A B, Enrichment.forget f = F :=
  (extension F).mp ((outer_markings F).mp
    (F.automatic fun x => (GlobularCylinder.criterion _).mp (h x)))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
