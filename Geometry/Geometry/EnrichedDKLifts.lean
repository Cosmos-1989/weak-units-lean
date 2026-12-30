module
public import Geometry.EnrichedMarkingCriterion

@[expose] public section

/-! # The local tests force the unique lift of a bare multiplicative map to a DK equivalence -/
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
theorem object_test (y : B.O) :
    (∃ x, Nonempty ((⟨F.obj x⟩ : Truncation B) ≅ ⟨y⟩)) ↔
    ∃ x, Enrichment.Extraction.Isomorphic B.op (F.obj x) y := by
  refine exists_congr fun x => ?_
  rw [← Enrichment.Actions.iso_iff]
  exact ⟨fun ⟨p⟩ => ⟨⟨p.hom,p.inv,p.hom_inv_id,p.inv_hom_id⟩⟩,
    fun ⟨p⟩ => ⟨Categories.iso p⟩⟩

theorem dk_lift :
    ((∀ y : B.O, ∃ x, Nonempty ((⟨F.obj x⟩ : Truncation B) ≅ ⟨y⟩)) ∧
      ∀ x y, pointwise (theta n) (send (marked (F.arr x y)))) ↔
    ∃! f : Enrichment.Functor A B, Enrichment.forget f = F ∧
      pointwise (theta (n+1)) (realize f) := by
  have e := (and_congr (forall_congr' (object_test F))
    (forall_congr' fun x => forall_congr' fun y => detects (marked (F.arr x y)))).trans F.dk_iff
  refine e.trans ⟨?_,?_⟩
  · rintro ⟨f,h,k,t⟩
    exact ⟨f,⟨h,(criterion f).mpr k⟩,fun g l => t g l.1⟩
  rintro ⟨f,⟨h,k⟩,_⟩
  exact ⟨f,h,(criterion f).mp k,fun _ l => Multiplicative.unique (l.trans h.symm)⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
