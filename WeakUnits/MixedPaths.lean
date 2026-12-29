module
public import WeakUnits.MixedTupleClosure

@[expose] public section

/-! # The same typed chain of intermediate sites for both truncation conventions -/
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
open Pasting (Arrow Map)

/-- A chain from (n,r) to (k,l) with j diagonal restrictions.
The composite functor is part of the index, independently of the
truncation placed on the presheaves. -/
inductive Path : Nat → (n r k l : Nat) → Fun (shape k l) (shape n r) → Type
  | empty (n r : Nat) : Path 0 n r n r (keep (shape n r))
  | step {j k l : Nat} (n r : Nat) {u : Fun (shape k l) (shape n (r+1))}
      (prev : Path j n (r+1) k l u) :
      Path (j+1) (n+1) r k l (join u (diagonal n r).toFun)

variable {j k l : Nat} {F : Fun (shape k l) (shape n r)}

def Path.addOuter (p : Path j n r k l F) : Path j n (r+1) k (l+1) (add F) := by
  induction p with
  | empty n r => exact .empty n (r+1)
  | step n r _ ih => exact .step n (r+1) ih

def whole : ∀ n, Path n n 0 0 n (rho n).toFun
  | 0 => .empty 0 0
  | n+1 => .step n 0 (whole n).addOuter

def Path.unrestricted (p : Path j n r k l F) :
    Route j (CSS k l) (CSS n r) F := by
  induction p with
  | empty n r => exact .empty (CSS n r)
  | step n r _ ih => exact .step n r ih

theorem Path.both (p : Path j n r k l F) {X Y : Pre (shape n r)} (f : Transform X Y) :
    (Theory.Local (CSS n r) f ↔ Theory.Local (CSS k l) (f.pull F)) ∧
      (Theory.Local (Truncated n r) f ↔ Theory.Local (Truncated k l) (f.pull F)) := by
  refine ⟨p.unrestricted.local_iff f,?_⟩
  induction p with
  | empty => exact Iff.rfl
  | step n r _ ih => exact (detects_bounded (n := n) (r := r) f).trans (ih _)

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
