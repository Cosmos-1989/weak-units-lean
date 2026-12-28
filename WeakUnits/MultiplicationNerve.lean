module
public import WeakUnits.BinaryUnitTest
public import WeakUnits.StrictProductProperty

@[expose] public section

/-! # Multiplication commutes with restriction and with all positive nerve coordinates -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B D : Type} {d n w : Nat}
    {S : Signature B d w} {R : Signature D d w}

variable {f g k : FaceMap R S} {i : Fin w}
    {U : Tower w S n} {V : Tower w R n}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {C : Type} {T : Signature C d w} {j : FaceMap T R} {W : Tower w T n}

theorem Operation.pre (o : Operation i f g k) (j : FaceMap T R) :
    Operation i (j.seq f) (j.seq g) (j.seq k) :=
  ⟨fun a => o.along (j.map a),fun z => o.higher (j.joint z)⟩

theorem Operation.substitute (o : Operation i f g k) (u : Strict j W V)
    (p : Strict f V U) (q : Strict g V U) :
    u.seq (o.multiply p q) = (o.pre j).multiply (u.seq p) (u.seq q) := by
  induction u generalizing B with
  | last =>
    cases p with
    | last => cases q; rfl
  | step m v ih =>
    cases p with
    | step r s =>
      cases q with
      | step t z =>
        exact congrArg (Strict.step (m.seq (o.pairing r t))) (ih (o.next r t) s z)

theorem Operation.coordinates (o : Operation i f g k) (p : Strict f V U) (q : Strict g V U)
    (z : (theta n).Obj) (a : D) (x : (V.system.atShape z).X a) :
    ((o.multiply p q).onNerve.atShape z).val a x =
      (U.system.atShape z).op (o.along a) ((p.onNerve.atShape z).val a x)
        ((q.onNerve.atShape z).val a x) := by
  induction p with
  | last => cases q; rfl
  | step m u ih =>
    cases q with
    | step l v =>
      refine String.ext (fun _ _ => rfl) ?_
      exact fun i => heq_of_eq (ih (o.next m l) v _ _ (x.cell i))

theorem factor (o : Operation i f g k) (j : FaceMap T R)
    (p : Strict (j.seq f) W U) (q : Strict (j.seq g) W U) :
    (zip (l := j) (f := f) (g := g) p q).seq (binary o U) = (o.pre j).multiply p q := by
  have e := zip_proj (l := j) (f := f) (g := g) p q
  unfold binary
  rw [Operation.substitute,e.1,e.2]

end
end WeakUnits.Cells.Native.Tower.Tensor
