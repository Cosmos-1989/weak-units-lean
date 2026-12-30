module
public import WeakUnits.BinaryTrees

@[expose] public section

/-! # Recognizing active maps, inert maps, globes and the lower skeleton -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
noncomputable section
variable {n : Nat}

theorem globe_iff (n : Nat) (x : (theta n).Obj) :
    globe n x ↔ (Support.thetaSystem n).globe x := by
  induction n with
  | zero => rfl
  | succ n h => exact and_congr Iff.rfl (forall_congr' fun _ => h _)

theorem lower_iff (n : Nat) (x : (theta n).Obj) : lower n x ↔ (height n).low x := by
  induction n with
  | zero => rfl
  | succ n h => exact forall_congr' fun _ => h _

theorem inert_iff (n : Nat) {x y} (f : (theta n).hom x y) :
    inert n f ↔ (Support.thetaSystem n).inert f := by
  induction n with
  | zero => rfl
  | succ n h =>
    exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => h _)

theorem active_iff (n : Nat) {x y} (f : (theta n).hom x y) :
    active n f ↔ (Support.thetaSystem n).active f := by
  induction n with
  | zero => rfl
  | succ n h =>
    exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => h _)

abbrev Tree (n : Nat) := {x : (theta n).Obj // Pure n x}

def ball (n : Nat) : Option (Tree n) → Prop
  | none => True
  | some x => globe n x.val

def bottom (n : Nat) : Option (Tree n) → Prop
  | none => True
  | some x => lower n x.val

def intervalOn (n : Nat) (w : Wide (theta n)) : ∀ {x y}, (restricted n w).hom x y → Prop
  | none, none, _ => True
  | some _, none, _ => False
  | none, some _, _ => False
  | some _, some _, f => inert n f.val

abbrev interval (n : Nat) {x y} (f : (shapes n).hom x y) := intervalOn n (site n) f

theorem ball_iff (x : (shapes n).Obj) : ball n x ↔ (system n).globe x := by
  cases x with
  | none => rfl
  | some x => exact globe_iff n x.val

theorem bottom_iff (x : (shapes n).Obj) : bottom n x ↔ low n x := by
  cases x with
  | none => rfl
  | some x => exact lower_iff n x.val

theorem interval_iff {x y} (f : (shapes n).hom x y) :
    interval n f ↔ (system n).inert f := by
  cases x <;> cases y
  · rfl
  · cases f
  · rfl
  exact inert_iff n f.val

end
end WeakUnits.Theta.Positive.PureSite.Direct
