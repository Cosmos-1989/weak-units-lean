module
public import WeakUnits.RowModelPresentation

@[expose] public section

/-! # Functoriality and comparison on realizations for represented diagram maps -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
variable (X : ModelFor A) (Y : ModelFor F) (Z : ModelFor G)

theorem marked_seq {U V W : Model n} (p : Arrow U V) (q : Arrow V W) :
    Decoding.marked (p.seq q) = (Decoding.marked p).seq (Decoding.marked q) := by
  apply Marking.Hom.ext
  change (p.seq q).read.onNerve.mor PUnit.unit = _
  rw [Globular.Arrow.read_seq]
  exact Mor.ext fun t _ z => Tower.Strict.app_seq p.read q.read t PUnit.unit z

theorem map_comp (u : Marking.Hom A F) (w : Marking.Hom F G) :
    (map X Y u).seq (map Y Z w) = map X Z (u.seq w) := by
  apply marked_inj
  rw [marked_seq, Y.lift_eq, X.lift_eq Z]
  exact congrArg (fun l => l.seq (w.seq Z.decode)) (X.map_square Y u)

def realized := Realization.send X.encode

def inverse := Realization.send X.decode

theorem realized_inverse :
    X.realized.thenMap X.inverse = Transform.id (X.obj.val.real PUnit.unit) :=
  (Realization.send_comp X.encode X.decode).symm.trans
    ((congrArg Realization.send X.left).trans (Realization.send_unit _))

theorem inverse_realized :
    X.inverse.thenMap X.realized = Transform.id (Realization.realize A) :=
  (Realization.send_comp X.decode X.encode).symm.trans
    ((congrArg Realization.send X.right).trans (Realization.send_unit _))

theorem natural (u : Marking.Hom A F) :
    (map X Y u).send.thenMap Y.realized = X.realized.thenMap (Realization.send u) :=
  (Realization.send_comp (Decoding.marked (map X Y u)) Y.encode).symm.trans
    ((congrArg Realization.send (X.map_square Y u)).trans (Realization.send_comp X.encode u))

end ModelFor
end
end WeakUnits.Cells.Native
