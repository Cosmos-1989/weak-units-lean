module
public import WeakUnits.TowerCoordinates

@[expose] public section

/-! # Equivalence of parallel cells by recursion using strictly lower tests -/

namespace WeakUnits.Cells.Native.Tower.Coord
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

variable {A : Layer S} {h : d < w} {R : Tower w S n} {U : Tower w A.next n}

def equivalent : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → Parallel U.layer
  | _,_,_,_,.last _ => fun _ => Eq
  | _,d,_,_,.step h _ U => Adjacent U.layer ⟨d,h⟩ rfl (equivalent U)

theorem related (r : (step h A U).Recursive) :
    Related (N := U.system) (h := h) (step h A U).marks = equivalent (step h A U) := by
  induction n generalizing B d with
  | zero =>
    cases U with
    | last L => exact Labels.adjacent_last (step h A (last L)).marks r.correct
  | succ n ih =>
    cases U with
    | step j L V =>
      have c := Labels.adjacent_next (K := V.system) (j' := j)
        (step h A (step j L V)).marks r.correct
      exact c.trans (congrArg (Adjacent L ⟨_,h⟩ rfl) (ih r.tail))

theorem classes (r : R.Recursive) (a : B) (x y : R.layer.X a) :
    ClassOf R.marks a (name R x) (name R y) ↔ equivalent R a x y := by
  cases R with
  | last L =>
    rw [Labels.ground_eq]
    exact Iff.rfl
  | step j L V =>
    rw [← related r]
    exact Iff.rfl

theorem named_product {i : Fin w} {a b c : B} (p : S.P i a b c)
    (x : R.layer.X a) (y : R.layer.X b) :
    (R.system.atShape (theta n).pt).op p (name R x) (name R y) =
      name R (R.layer.op p x y) := by
  cases R with
  | last => rfl
  | step => exact String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

end
end WeakUnits.Cells.Native.Tower.Coord
