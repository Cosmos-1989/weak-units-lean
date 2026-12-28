module
public import WeakUnits.TowerSelectors

@[expose] public section

variable {width : Nat}

/-! # Point selection in dimensions zero through three over every ambient boundary -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)

theorem boundary {U : Tower width S n} : d ≤ width → d+n ≤ width := by
  induction U with
  | last => exact id
  | @step B d n S h A U ih => exact fun _ => (Nat.add_right_comm d 1 n) ▸ ih h

def choose (e : d+n ≤ width) (b : n ≤ 3) {U : Tower width S n} (r : U.Recursive)
    (x : U.layer.X a) : Selector e U x := by
  cases U with
  | last X => exact zero (A := X) e x
  | step h X U =>
    cases U with
    | last L => exact select1 (h := h) (L := L) e r x
    | step j L U =>
      cases U with
      | last K => exact select2 (h := h) (j := j) (K := K) e r x
      | step l K U =>
        cases U with
        | last Y => exact select3 (h := h) (j := j) (l := l) (Y := Y) e r x
        | step => omega

theorem point_object (d n : Nat) (e : d+n ≤ width) :
    ∃ p : (point d n e).layer.X (), ∀ q, p = q := by
  cases n with
  | zero => exact ⟨(),fun _ => rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨(),fun _ => rfl⟩
    | succ => exact ⟨(),fun _ => rfl⟩

theorem lemma_14_1 (e : d+n ≤ width) (b : n ≤ 3) {U : Tower width S n} (r : U.Recursive)
    (x : U.layer.X a) :
    (point d n e).Recursive ∧ Nonempty (Selector e U x) ∧
      ∃ p : (point d n e).layer.X (), ∀ q, p = q :=
  ⟨(resolution d n e).recursive,⟨choose e b r x⟩,point_object d n e⟩

end
end WeakUnits.Cells.Native.J
