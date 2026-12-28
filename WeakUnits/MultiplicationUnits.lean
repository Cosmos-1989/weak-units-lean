module
public import WeakUnits.TowerMultiplication
public import WeakUnits.CellCompositions

@[expose] public section

/-! # Unit preservation for products of two strict maps -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B D : Type} {d n w : Nat}
    {S : Signature B d w} {R : Signature D d w}

variable {f g k : FaceMap R S} {i : Fin w}
    {A : Layer S} {L : Layer R} {U : Tower w S n} {V : Tower w R n}

variable {o : Operation i f g k}

def Operation.closed (o : Operation i f g k) (U : Tower w S n) : Prop :=
  ∀ a, ClosedOp U (o.along a)

theorem head_mul (o : Operation i f g k) (p : Strict f V U) (q : Strict g V U) :
    head (o.multiply p q) = o.pairing (head p) (head q) := by
  cases p <;> cases q <;> rfl

theorem Operation.preserves (c : o.closed U) {p : Strict f V U} {q : Strict g V U}
    (r : p.preservesCells) (s : q.preservesCells) : (o.multiply p q).preservesCells := by
  induction p with
  | last =>
    cases q with
    | last => trivial
  | @step D B d n R S f h L A V U m u ih =>
    cases q with
    | step l t =>
      constructor
      · change Strict.keepsCells h (o.pairing m l) ((o.next m l).multiply u t)
        intro a x v b
        erw [head_mul (o.next m l) u t]
        exact (c a).1 _ _ _ _ (r.1 a x v b) (s.1 a x v b)
      apply ih (o := o.next m l) _ r.2 s.2
      intro a
      exact (c a.wall).2 _ _ _ _

end
end WeakUnits.Cells.Native.Tower.Tensor
