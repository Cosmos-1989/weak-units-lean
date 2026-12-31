module
public import Geometry.PositionRank
public import Geometry.StrictOrderSums

@[expose] public section

/-! # Disjoint occurrence sums with independently chosen histories in both factors and the output -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook Steps3)
open Words Orders Factorizations
noncomputable section
open Rewriting.Marked (precedes)
variable (P : Globes.Internal.Computad)
variable {a b c : (Globes.cells 3 3).obj P.T} {d : Rewriting.Axis}
variable {l k m : Steps3 P.syntax₃}
def merge (t : P.Product d a b c)
    (f : P.Runs₃ a l) (g : P.Runs₃ b k) (h : P.Runs₃ c m) :
    (Fin l.length ⊕ Fin k.length) ≃ Fin m.length :=
  ((Equiv.sumCongr (position P a f) (position P b g)).trans
    (lemma_3_3 P t).toEquiv).trans (position P c h).symm

theorem merge_position (t : P.Product d a b c)
    (f : P.Runs₃ a l) (g : P.Runs₃ b k) (h : P.Runs₃ c m) (i : Fin l.length ⊕ Fin k.length) :
    position P c h (merge P t f g h i) =
      lemma_3_3 P t (Sum.map (position P a f) (position P b g) i) :=
  (position P c h).apply_symm_apply _

theorem merge_name (t : P.Product d a b c)
    (f : P.Runs₃ a l) (g : P.Runs₃ b k) (h : P.Runs₃ c m) (i : Fin l.length ⊕ Fin k.length) :
    P.name h (merge P t f g h i) = P.occurrenceMap t (Sum.map (P.name f) (P.name g) i) := by
  rw [← position_name,merge_position]
  cases i <;> rfl

theorem merge_order (t : P.Product d a b c)
    (f : P.Runs₃ a l) (g : P.Runs₃ b k) (h : P.Runs₃ c m) (i j : Fin l.length ⊕ Fin k.length) :
    precedes m (merge P t f g h i) (merge P t f g h j) ↔
      Rewriting.sumOrder (precedes l) (precedes k) i j := by
  rw [← P.name_order h,merge_name,merge_name]
  refine Iff.trans ((P.lemma_3_3 t).disjoint
    (Sum.map (P.name f) (P.name g) i) (Sum.map (P.name f) (P.name g) j)) ?_
  cases i <;> cases j
  · exact P.name_order f _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact P.name_order g _ _

end
end WeakUnits.Geometry.Subdivision.StrictHistories
