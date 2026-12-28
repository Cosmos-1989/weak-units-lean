module
public import WeakUnits.IntrinsicTowerMarks
public import WeakUnits.PointResolutions

@[expose] public section

variable {width : Nat}

/-! # The point resolution as a recursive tower of actual free layers -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

theorem room {d n : Nat} (e : d+(n+1) ≤ width) : d < width :=
  Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right d n)) e

theorem rest {d n : Nat} (e : d+(n+1) ≤ width) : d+1+n ≤ width :=
  (Nat.add_right_comm d n 1) ▸ e

/-- One generator over every pair of parallel faces before the last layer.
The last layer has exactly one cell at each boundary. -/
def above : {B : Type} → {d : Nat} → {S : Signature B d width} →
    (A : Layer S) → (n : Nat) → d + (n+1) ≤ width → Tower width S (n+1)
  | _,_,_,A,0,e => .step (room e) A (.last (indiscrete A.next))
  | _,_,_,A,n+1,e => .step (room e) A (above (level A) n (rest e))

def point (d : Nat) : (n : Nat) → d+n ≤ width → Tower width (Slice.signature (directions := width) d) n
  | 0,_ => .last (vertex d width)
  | n+1,e => above (vertex d width) n e

structure Resolution (U : Tower width S n) : Prop where
  recursive : U.Recursive
  resolved : PointModel.Resolved U.marks

theorem ground (S : Signature B d width) :
    Resolution (.last (indiscrete S)) :=
  ⟨trivial,PointModel.base⟩

theorem lift_marks {U : Tower width A.next n} (h : d < width) (r : Resolution U) :
    (Tower.step h A U).marks = PointModel.lift h U.marks :=
  Tower.determine (U := U) rfl (PointModel.loops r.resolved h)

theorem step {U : Tower width A.next n} (h : d < width)
    (g : ∀ a, Nonempty (A.X a)) (r : Resolution U) :
    Resolution (.step h A U) := by
  have e := lift_marks h r
  refine ⟨(Tower.admits_iff e).mpr ⟨r.recursive,(PointModel.layer r.resolved h).admits⟩,?_⟩
  rw [e]
  exact PointModel.step r.resolved h g

theorem above_resolution (A : Layer S) (g : ∀ a, Nonempty (A.X a)) (n : Nat)
    (e : d + (n+1) ≤ width) : Resolution (above A n e) := by
  induction n generalizing B d with
  | zero => exact step _ g (ground A.next)
  | succ n ih =>
    exact step _ g (ih (level A) (fun b => ⟨PointModel.gen A b⟩) (by omega))

theorem resolution (d n : Nat) (e : d+n ≤ width) : Resolution (point d n e) := by
  cases n with
  | zero => exact ground _
  | succ m => exact above_resolution _ (fun _ => ⟨()⟩) m e

end
end WeakUnits.Cells.Native.J
