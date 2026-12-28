module
public import WeakUnits.TowerProduct

@[expose] public section

/-! # Strict composition on pairs of maps by interchange -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B D : Type} {d n w : Nat}
    {S : Signature B d w} {R : Signature D d w}

variable {f g k : FaceMap R S} {i : Fin w}
    {A : Layer S} {L : Layer R} {U : Tower w S n} {V : Tower w R n}

/-- Lower directions are fixed on the chosen boundary.
The active directions of the domain lie above the binary product. -/
structure Operation (i : Fin w) (f g k : FaceMap R S) : Prop where
  along : ∀ a, S.P i (f.map a) (g.map a) (k.map a)
  higher : ∀ {j a b c}, R.P j a b c → i < j

def Operation.pairing (o : Operation i f g k) (p : Step f L A) (q : Step g L A) : Step k L A where
  val a x := A.op (o.along a) (p.val a x) (q.val a x)
  mult := by
    intro j a b c r x y
    have u : p.val c (L.op r x y) = A.op (f.joint r) (p.val a x) (p.val b y) := p.mult r x y
    have v : q.val c (L.op r x y) = A.op (g.joint r) (q.val a x) (q.val b y) := q.mult r x y
    exact (congr (congrArg (A.op (o.along c)) u) v).trans (A.laws.2 (o.higher r)
      (f.joint r) (g.joint r) (o.along c) (o.along a) (o.along b) (k.joint r) _ _ _ _)

theorem Operation.next (o : Operation i f g k) (p : Step f L A) (q : Step g L A) :
    Operation i p.next q.next (o.pairing p q).next where
  along a := low (o.along a.wall) (p.val _ a.src) (p.val _ a.tgt) (q.val _ a.src) (q.val _ a.tgt)
  higher := by
    intro j a b c r
    cases r with
    | low r => exact o.higher r
    | @top h a => exact Nat.lt_of_lt_of_eq (S.below (o.along a)) h.symm

def Operation.multiply (o : Operation i f g k) (p : Strict f V U) (q : Strict g V U) : Strict k V U := by
  clear A L
  induction p with
  | last p =>
    cases q with
    | last q => exact .last (o.pairing p q)
  | step p u ih =>
    cases q with
    | step q v => exact .step (o.pairing p q) (ih (o.next p q) v)

end
end WeakUnits.Cells.Native.Tower.Tensor
