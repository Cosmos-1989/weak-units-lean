module
public import WeakUnits.CellLevel
public import WeakUnits.ChangingTwoCells

@[expose] public section

/-! # Changing images of two-generators as a strict map from the same free source -/
namespace WeakUnits.Cells.Native.Levels.Changes
open Theta Theta.Site Theta.Indexed Theta.Positive Theta.Positive.PureSite
open Native.FreeSource Plane Plane.Comparison
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}
variable (a : StrictMap (free₂ G) P)

abbrev Values := ∀ w, G w → P.two.X (a.one.next.map w)

def change (t : Values a) : StrictMap (free₂ G) P :=
  let newStep := Bundle.extend (V := P.two) a.one.next t
  let noThree := Bundle.void newStep.next P.three
  ⟨a.obj,a.one,newStep,noThree,Bundle.void noThree.next P.four⟩

theorem on_generator (t : Values a) (w) (x : G w) :
    (change a t).two.val w (includeGen (PathCode.paths E).next x) = t w x := rfl

def Related (t : Values a) : Prop :=
  ∀ w (x : G w), P.rel2 (a.one.next.map w)
    (a.two.val w (includeGen (PathCode.paths E).next x)) (t w x)

theorem input_changed (l : AtThree.FullLabels P R) (t : Values a) :
    input l (change a t) = (input l a).replace t := rfl

theorem unchanged : change a
    (fun w x => a.two.val w (includeGen (PathCode.paths E).next x)) = a := by
  cases a with
  | mk obj one two three four =>
    have e : Bundle.extend (V := P.two) one.next
        (fun w (x : G w) => two.val w (includeGen (PathCode.paths E).next x)) = two :=
      StrictSide.free_ext fun _ _ => rfl
    unfold change
    dsimp only
    rw [e]
    have d : Bundle.void two.next P.three = three := Step.ext fun _ x => nomatch x
    rw [d]
    have f : Bundle.void three.next P.four = four := Step.ext fun _ x => nomatch x
    rw [f]

end
end WeakUnits.Cells.Native.Levels.Changes
