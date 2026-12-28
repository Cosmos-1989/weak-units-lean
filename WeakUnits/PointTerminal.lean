module
public import WeakUnits.PointBoundaries

@[expose] public section

variable {width : Nat}

/-! # The actual map from the walking point to the terminal tower -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord


def terminal : {B : Type} → {d : Nat} → (S : Signature B d width) → (n : Nat) → d+n ≤ width → Tower width S n
  | _,_,S,0,_ => .last (indiscrete S)
  | _,_,S,n+1,e => .step (room e) (indiscrete S) (terminal (indiscrete S).next n (rest e))

theorem terminal_resolution (S : Signature B d width) (n : Nat) (e : d+n ≤ width) :
    Resolution (terminal S n e) ∧ Filled (terminal S n e) := by
  induction n generalizing B d with
  | zero => exact ⟨ground _,fun _ => ⟨⟨()⟩,inferInstanceAs (Subsingleton Unit)⟩⟩
  | succ n ih =>
    have k := ih (indiscrete S).next (by omega)
    exact ⟨step _ (fun _ => ⟨()⟩) k.1,fun _ => ⟨()⟩,k.2⟩

def forgetStep (f : FaceMap S T) (A : Layer S) : Step f A (indiscrete T) :=
  ⟨fun _ _ => (),fun _ _ _ => rfl⟩

def forget (R : Tower width S n) (f : FaceMap S T) (e : d+n ≤ width) :
    Strict f R (terminal T n e) := by
  induction R generalizing C with
  | last A => exact .last (forgetStep f A)
  | step h A U ih => exact .step (forgetStep f A) (ih _ (by omega))

theorem unique (R : Tower width S n) (f : FaceMap S T) (e : d+n ≤ width)
    (p : Strict f R (terminal T n e)) : p = forget R f e := by
  induction R generalizing C with
  | last A =>
    cases p with
    | last m => exact congrArg Strict.last (Step.ext fun _ _ => rfl)
  | step h A U ih =>
    cases p with
    | step m q =>
      have g : m = forgetStep f A := Step.ext fun _ _ => rfl
      subst m
      exact congrArg (Strict.step _) (ih _ _ q)

theorem projection (d n) (e : d+n ≤ width) :
    ∃ t : Strict (FaceMap.ident (Slice.signature (directions := width) d)) (point d n e)
        (terminal (Slice.signature (directions := width) d) n e),
      t.preservesCells ∧ t.cellDK ∧ ∀ u, u = t := by
  let t := forget (point d n e) (FaceMap.ident _) e
  have v := (terminal_resolution (Slice.signature (directions := width) d) n e).2
  exact ⟨t,v.preserves t,(point_filled d n e).dk v t,unique _ _ _⟩

end
end WeakUnits.Cells.Native.J
