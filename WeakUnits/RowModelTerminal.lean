module
public import WeakUnits.RowModelMaps
public import WeakUnits.WalkingProjection

@[expose] public section

/-! # The terminal strict tower has exactly one element over every positive shape, always marked -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
namespace ModelFor
open Labels.Arrays.PointModel (indiscrete)
variable {B : Type} {d n w : Nat} (S : Signature B d w) (b : d+n ≤ w) (a : B)
theorem terminal_values (t : (theta n).Obj) :
    Nonempty (((J.terminal S n b).system.atShape t).X a) ∧
      Subsingleton (((J.terminal S n b).system.atShape t).X a) := by
  induction n generalizing B d with
  | zero => exact ⟨⟨()⟩,inferInstanceAs (Subsingleton Unit)⟩
  | succ n ih =>
    let V := J.terminal (indiscrete S).next n (J.rest b)
    have h (c : (indiscrete S).Ends) (s : (theta n).Obj) := ih (indiscrete S).next (J.rest b) c s
    change Nonempty (String V.system a t) ∧ Subsingleton (String V.system a t)
    refine ⟨⟨⟨fun _ _ => (),fun i => Classical.choice (h _ (t.slot i)).1⟩⟩,⟨?_⟩⟩
    intro r s
    apply String.ext
    · exact fun _ _ => rfl
    exact fun i => heq_of_eq ((h _ (t.slot i)).2.elim _ _)

theorem terminal_marks (i : Fin n)
    (u : ((J.terminal S n b).system.atShape ((globes n).upper i)).X a) :
    ((J.terminal S n b).marks a).has i u := by
  induction n generalizing B d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let V := J.terminal (indiscrete S).next n (J.rest b)
    refine Fin.cases ?_ (fun k => ?_) i u
    · intro t
      have c := (J.terminal_resolution S (n+1) b).1.recursive
      obtain ⟨x,e⟩ := c.admits.units a ()
      exact ⟨(),x,(c.weak x).mp e,(terminal_values S b a _).2.elim _ _⟩
    · intro t
      let z := String.readBead V.system ((globes n).upper k) t
      exact ih _ (J.rest b) z.1 k z.2

end ModelFor
end
end WeakUnits.Cells.Native
