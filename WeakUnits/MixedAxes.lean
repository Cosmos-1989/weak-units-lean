module
public import WeakUnits.GridGenerators
public import WeakUnits.DerivedModelTest

@[expose] public section

/-! # Mixed sites with r simplex directions over a theta category -/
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

/-- The index Δ^r × Θₙ, with the outermost simplex coordinate first. -/
def shape (n : Nat) : Nat → Cat :=
  Nat.rec (theta n) (fun _ T => delta T)

/-- The complete Segal condition at every stage of the change of site.
In particular the object row is essentially constant in all inner variables. -/
def CSS (n : Nat) : ∀ r, Pre (shape n r) → Prop
  | 0, X => CompleteSegal (n := n) X
  | r+1, X => Regular (C := shape n r) X ∧ AxisComplete (C := shape n r) X ∧
      ∀ m, CSS n r (lane (C := shape n r) X m)

theorem CSS.fibrant {X : Pre (shape n r)} (h : CSS n r X) : InjectiveFibrant X := by
  cases r with
  | zero => exact Outer.CompleteSegal.fibrant h |>.injective
  | succ _ => exact h.1.injective

theorem CSS.row {X : Pre (shape n (r+1))} (h : CSS n (r+1) X) (i : Nat) :
    CSS n r (lane (C := shape n r) X i) := h.2.2 i

def wall (n : Nat) : ∀ r, Wide (shape (n+1) r)
  | 0 => Unital.outer (theta n)
  | r+1 => lattice (shape (n+1) r)

/-- Identity in the first r places, followed by the diagonal
([m], c) ↦ [m](c,…,c). -/
def diagonal (n : Nat) : ∀ r, Index (lattice (shape n r)) (wall n r)
  | 0 => Prolong.index (theta n)
  | r+1 => Prolong.Full.InnerIndex.along (diagonal n r)

theorem terminal (n r : Nat) :
    (diagonal n r).obj (shape n (r+1)).pt = (shape (n+1) r).pt := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun x => (0,x)) ih

theorem first {X : Pre (shape n 1)} :
    CSS n 1 X ↔ Layer (n := n) X :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.toRegular,h.axis,h.each⟩⟩

theorem last {X : Pre (shape 0 r)} :
    CSS 0 r X ↔ Multi.Fold r X := by
  induction r with
  | zero => exact ⟨fun h => CSS.fibrant h,fun h => Multi.base_complete h⟩
  | succ r ih => exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ => ih))

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
