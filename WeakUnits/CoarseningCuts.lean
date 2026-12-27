module
public import WeakUnits.RealizationOfCuts

@[expose] public section

/-! # Forgetting marks is active coarsening with the prescribed labels -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

namespace CutChain
variable {a b c : CutChain x n}

theorem Listing.refines (s : Listing a) (t : Listing b) (h : Includes a b) :
    Division.le s.division t.division := by
  obtain ⟨f,e⟩ := Runs.along (f := s.index) t.inc
    (fun i k => (t.all i).mpr (h.mark ((s.all i).mp k)))
  have p : Increasing f := Increasing.cancel (e.symm ▸ s.inc : Increasing (f.comp t.index))
  have u : Support.Ordinal.Active f := by
    apply Runs.active t.inc
    intro i w
    rw [e,s.active.1,s.active.2]
    exact ⟨Nat.zero_le _,b.bound ((t.all i).mp w)⟩
  apply Refines.from_blocks (P := s.shape) (Q := t.shape) (s := s.strip) (t := t.strip) f p u
  intro i
  apply Stage.cell.inj
  refine (congrArg cell (s.entry i)).trans ((s.label_eq i).symm.trans ?_)
  refine (h.agree (s.marked _ _) (s.marked _ _) (s.inc.step i)).trans ?_
  have v := t.reads (p.step i) (f.bound _ i.isLt)
  have d (j hj) : t.index.atV _ (f.bound j hj) = s.index.atV j hj :=
    congrArg (fun q => Arrow.atV q j hj) e
  rw [d,d] at v
  exact v

abbrev realize (a : CutChain x n) := a.list.division

theorem Includes.refines (h : Includes a b) : Division.le a.realize b.realize :=
  Listing.refines a.list b.list h

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
