module
public import WeakUnits.PairedCellsAct
public import WeakUnits.MultiplicationUnits

@[expose] public section

/-! # Preservation of units by a binary operation is exactly the cellwise closure test -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B D : Type} {d n w : Nat}
    {S : Signature B d w} {R : Signature D d w}

variable {f g k : FaceMap R S} {i : Fin w}
    {U : Tower w S n} {o : Operation i f g k}

def binary (o : Operation i f g k) (U : Tower w S n) :
    Strict k (product f g U U).obj U :=
  o.multiply (product f g U U).fst (product f g U U).snd

theorem binary_preserves (r : U.Recursive) (e : o.closed U) :
    (binary o U).preservesCells :=
  Operation.preserves e ((Strict.marked_cells (recursive f g r r) r _).mp (first_marked f g r r))
    ((Strict.marked_cells (recursive f g r r) r _).mp (second_marked f g r r))

theorem binary_closed (r : U.Recursive) (e : (binary o U).preservesCells) : o.closed U := by
  induction U generalizing D with
  | last => exact fun _ => trivial
  | step h A U ih =>
    let b := first f g A A
    let c := second f g A A
    let m := o.next b c
    change Strict.keepsCells h (o.pairing b c) (binary m U) ∧ (binary m U).preservesCells at e
    intro a
    constructor
    · intro x y u v l j
      let z : (pair f g A A).X a := (x,y)
      let t := combine b.next c.next U U (bd z z) u v
      have w := e.1 a z t (combine_acts r.tail r.tail z l j)
      have m' := projections b.next c.next (bd z z) (U := U) (V := U) u v
      have t' : (head (binary m U)).val (bd z z) t =
          U.layer.op (low (o.along a) x x y y) u v := by
        unfold binary
        rw [head_mul]
        exact congr (congrArg (U.layer.op (low (o.along a) x x y y)) m'.1) m'.2
      erw [t'] at w
      exact w
    intro x x' y y'
    exact ih (o := m) r.tail e.2 ⟨a,(x,y),(x',y')⟩

theorem binary_iff (r : U.Recursive) :
    (binary o U).Marked ↔ o.closed U :=
  (Strict.marked_cells (recursive f g r r) r _).trans
    ⟨binary_closed r,binary_preserves r⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
