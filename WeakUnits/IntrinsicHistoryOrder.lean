module
public import WeakUnits.ChosenHistoryOrder
public import WeakUnits.StrictOccurrenceProducts
public import WeakUnits.EventTransport

@[expose] public section

/-! # Order on every strict three-cell and every numbering by a history -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Computad.Occurrences Rewriting.Syntax Words Cutting
open Rewriting.Marked (Graph precedes)
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l k : Steps3 P.syntax₃}

theorem history_exists (a : TopCells 3 P.T) : ∃ l, P.Runs₃ a l := by
  let D := data (P.top a)
  obtain ⟨l,h⟩ := D.schedule (.refl _) D.start
  exact ⟨l,(P.runs_volume a l).mpr ((reading_iff _ _).mpr (D.valid.mpr ⟨_,h⟩))⟩

/-- Keep the top cell fixed while numbering events by positions in a
particular history. This allows direct comparison with the occurrence
set used for the subdivision category. -/
def numbering (h : P.Runs₃ a l) :
    Events (model3 P.syntax₃) (P.top a).val (Fin l.length) where
  base := (orbitEvents l).base
  nodup := (orbitEvents l).nodup
  all := (orbitEvents l).all
  rel := precedes l
  irr := (orbitEvents l).irr
  trans := (orbitEvents l).trans
  start := (orbitEvents l).start
  run := (orbitEvents l).run
  schedule := (orbitEvents l).schedule
  valid := by
    intro m
    exact (reading_iff (P.top a) m).symm.trans
      (((P.runs_volume a m).symm.trans ((P.history_class h m).trans
        (orbit_iff.trans orbit_eq.symm))).trans (orbitEvents l).valid)
  orders := (orbitEvents l).orders
  size := (orbitEvents l).size
  named := (orbitEvents l).named
  actual := (orbitEvents l).actual
  lift := (orbitEvents l).lift
  exchange := (orbitEvents l).exchange

theorem every_history (a : TopCells 3 P.T) :
    Schedule (P.top a) ∧ (∃ l, P.Runs₃ a l) ∧ ∀ l, P.Runs₃ a l → P.Ordered a l :=
  ⟨(P.theorem_3_2 a).1,P.history_exists a,fun _ h => P.chosen_order h⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
