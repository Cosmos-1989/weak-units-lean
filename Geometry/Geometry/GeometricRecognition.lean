module
public import Geometry.EquivalenceLocus
public import WeakUnits.GlobularRepresentation

@[expose] public section

/-! # Geometric representation and recognition by fixed-boundary tests -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

open Cells Cells.Native
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Realization (Pointwise)
open RecognitionTest

/-- The recognized components are clopen. Every point on one of them
induces a comparison unique up to a path of presheaf maps. Conversely
every pointwise equivalence from a recursive source lands there. -/
theorem lemma_8_1 {n : ℕ} (T : Globular n) {X : Pre (theta n)}
    (k : CompleteSegal X) (t : Top X) :
    IsClopen (locus T X) ∧
    (∀ z, z ∈ locus T X ↔ T.Recursive ∧
      ∃ j : Transform (T.real .unit) X, induces z j ∧ Pointwise j) ∧
    (∀ z ∈ locus T X, ∃ j : Transform (T.real .unit) X, induces z j ∧
      CellsTest.detects j ∧ (∀ x, RealizedEquivalence (j.val x)) ∧
      ∀ l, induces z l → Joined (vertex (allMaps T X) j.plain) (vertex _ l.plain)) ∧
    (∀ r : T.Recursive, MarkedSpace.IsEquivalence (classify r k t)) := by
  refine ⟨locus_clopen,exact_locus k t,?_,fun r => classification r k t⟩
  intro z h
  obtain ⟨r,j,p,e,f,g⟩ := recognize k t z h
  exact ⟨j,p,(CellsTest.iff_pointwise j (T.complete _) k
    (Recognition.truncated r _) t).mpr e,f,g⟩

/-- The selected representative has recursive units. Both inverse laws
give paths in the realized mapping spaces, and for every complete
truncated target its equivalence space is classified by the boundary
tests on coherent rectangular labellings. -/
theorem theorem_1_1 {X : Pre (theta 4)} (k : CompleteSegal X) (t : Top X) :
    let S := Globular.selected k t
    ∃ (j : Transform (S.val.real .unit) X) (b : Transform X (S.val.real .unit)),
      Pointwise j ∧ CellsTest.detects j ∧
      (∀ x, RealizedEquivalence (j.val x)) ∧
      Joined (vertex ((S.val.real .unit).maps (S.val.real .unit)) (j.thenMap b).plain)
        (vertex _ (Transform.id _).plain) ∧
      Joined (vertex (X.maps X) (b.thenMap j).plain) (vertex _ (Transform.id _).plain) ∧
      vertex (labellings S.val X) (ofMap (T := S.val) j) ∈ locus S.val X ∧
      ∀ {Y : Pre (theta 4)} (l : CompleteSegal Y) (u : Top Y),
        MarkedSpace.IsEquivalence (classify S.property l u) := by
  let S := Globular.selected k t
  obtain ⟨j,e⟩ := Globular.selected_comparison k t
  obtain ⟨b,p,q⟩ := e.local.inverse (S.val.complete _) k
  exact ⟨j,b,e,(CellsTest.iff_pointwise j (S.val.complete _) k (Globular.top S) t).mpr e,
    fun x => of_hequiv (e x),joined_iff.mpr p,joined_iff.mpr q,
    (at_label k _).mpr (from_equivalence S.property k e),fun l u => classification S.property l u⟩

end
end WeakUnits.Geometry
