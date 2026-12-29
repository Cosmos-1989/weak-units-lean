module
public import WeakUnits.MixedAxes

@[expose] public section

/-! # Stability of the mixed Segal tests under injective replacement and diagonal restriction -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}

open Prolong.Full.InnerIndex (globular)
open Ran (identical)

theorem promote {X : Pre (delta C)} {Y : Pre (delta D)} (F : Index V W)
    (e : F.obj D.pt = C.pt) (h : Regular X) (u : AxisComplete X)
    (k : InjectiveFibrant Y) (q : Transform (descend F X) Y) (w : ∀ t, HEquiv (q.val t)) :
    Regular Y ∧ AxisComplete Y :=
  ⟨⟨k,globular F q w h.zero,Prolong.Full.InnerIndex.segal F q w h.injective k h.spines⟩,
   (Prolong.Full.InnerIndex.axis_iff F q w e).mp u⟩

theorem CSS.transfer {X Y : Pre (shape n r)} (h : CSS n r X)
    (k : InjectiveFibrant Y) (p : Transform X Y) (w : ∀ t, HEquiv (p.val t)) : CSS n r Y := by
  induction r with
  | zero => exact Row.complete_transfer h k p w
  | succ r ih =>
    obtain ⟨g,b⟩ := promote (identical (Wide.all (shape n r))) rfl h.1 h.2.1 k p w
    exact ⟨g,b,fun i => ih (h.row i) (row_injective g.fibrant i)
      (laneMap p i) (fun t => w (i,t))⟩

abbrev restrict (X : Pre (shape (n+1) r)) : Pre (shape n (r+1)) :=
  X.pull (diagonal n r).toFun

theorem forward {X : Pre (shape (n+1) r)} {Y : Pre (shape n (r+1))}
    (h : CSS (n+1) r X) (k : InjectiveFibrant Y) (p : Transform (restrict X) Y)
    (w : ∀ t, HEquiv (p.val t)) : CSS n (r+1) Y := by
  induction r with
  | zero => exact first.mpr (Prolong.Full.layer_of_sample p h k w)
  | succ r ih =>
    obtain ⟨g,b⟩ := promote (diagonal n r) (terminal n r) h.1 h.2.1 k p w
    exact ⟨g,b,fun i => ih (h.row i) (row_injective g.fibrant i)
      (laneMap p i) (fun t => w (i,t))⟩

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
