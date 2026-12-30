module
public import Geometry.StrictHistoryOrders
public import Geometry.OccurrenceSums
public import Mathlib.Data.Fintype.Sum
public import WeakUnits.StrictOccurrenceProducts

@[expose] public section

/-! # Order isomorphisms for the two lower compositions of internal three-cells -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) {a b c : (Globes.cells 3 3).obj P.T} {d : Rewriting.Axis}

def lemma_3_3 (h : P.Product d a b c) : (Occ P a ⊕ Occ P b) ≃o Occ P c :=
  Occurrence.product (P.computation h).1 (P.computation h).2

theorem left (h : P.Product d a b c) (i : Occ P a) :
    (lemma_3_3 P h (.inl i)).name = P.occurrenceMap h (.inl i.name) := rfl

theorem right (h : P.Product d a b c) (i : Occ P b) :
    (lemma_3_3 P h (.inr i)).name = P.occurrenceMap h (.inr i.name) := rfl

theorem count (h : P.Product d a b c) :
    (P.top c).val.count = (P.top a).val.count + (P.top b).val.count := by
  have e := (Fintype.card_congr (lemma_3_3 P h).toEquiv).symm
  rw [Fintype.card_sum] at e
  unfold Occ at e
  rw [Occurrence.card,Occurrence.card,Occurrence.card] at e
  exact e

theorem empty_sum (h : P.Product d a b c) :
    Globes.Internal.Old 3 P.k c ↔
      Globes.Internal.Old 3 P.k a ∧ Globes.Internal.Old 3 P.k b := by
  rw [← idle,← idle,← idle]
  let e := lemma_3_3 P h
  refine ⟨fun z => ⟨⟨fun i => z.false (e (.inl i))⟩,⟨fun j => z.false (e (.inr j))⟩⟩,?_⟩
  rintro ⟨s,t⟩
  exact ⟨fun i => Sum.elim s.false t.false (e.symm i)⟩

end
end WeakUnits.Geometry.Subdivision.StrictHistories
