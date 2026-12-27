module
public import WeakUnits.SlotChoices

@[expose] public section

/-! # The single-globe class tests imply coverage on every family of generators -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}

variable {G K L : U.Ends → Type}

namespace Tracks
variable {Q : Choices K} {b : Scene K Y 0} (T : Tracks Q b)
    (f : ∀ u, G u → K u) (t : Subst G K)
variable (a : Domain G) (w : a.terms.New)

abbrev ends (b : Scene K Y 0) := Globes.pair
  (a.cut w (Change.on (Subst.rename f) b)) (a.cut w (Change.on t b))

abbrev readers (i : Slot a w) := T.read f t (a.origin w i)

abbrev atEnds (b : Scene K Y 0) (i : Slot a w) :=
  Globes.cellEnds (a.attachment w) (Globes.restricted (a.terms.ground w) (ends f t a w b)) i

theorem cell_pair (b : Scene K Y 0) (i : Slot a w) :
    atEnds f t a w b i = Change.endpoints b _ (f _ (a.origin w i).2)
      (t.image _ (a.origin w i).2) := by
  funext j
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl|rfl
  · exact (a.slot_value w (Change.on (Subst.rename f) b) i).trans (b.congr _ _ (read_inj rfl))
  exact (a.slot_value w (Change.on t b) i).trans (b.congr _ _ (disk_read _).symm)

theorem base_pair (b : Scene K Y 0) (i : Slot a w) :
    (Globes.rim (a.attachment w) Y i).app
      (Globes.fixed (a.attachment w) (a.terms.ground w) (ends f t a w b)) =
        Change.fixing b _ (f _ (a.origin w i).2) := by
  have h := Globes.square (a.attachment w)
    (Globes.restricted (a.terms.ground w) (ends f t a w b) 0) i
  have r := congrFun (cell_pair f t a w b i) 0
  exact congrArg (fun y => (space boundary Y).constant y 1)
    (h.symm.trans (congrArg (evaluate Y boundary).app r))

theorem covers_slots : Globes.Covers (a.attachment w) (a.terms.ground w)
    (ends f t a w b) (T.readers f t a w) := by
  intro i
  rw [base_pair,show Globes.cellEnds _ _ _ = _ from cell_pair f t a w b i]
  exact T.covers _ _ _

end Tracks

end Comparison

end
end WeakUnits.Cells.Plane
