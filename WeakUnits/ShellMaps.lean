module
public import WeakUnits.RaisedDisks

@[expose] public section

/-! # Strict functors out of the boundary and evaluation on every face -/
namespace WeakUnits.StrictTower.Tests.Shell
open Theta Theta.Site
noncomputable section
variable {n : Nat} {V : Cartesian} {P : Tests V n} {v w z u : (theta n).Obj}
    {X Y : V.Obj} (R : P.Shell w) (h : P.ForFaces u v)

abbrev boundary (w : (theta n).Obj) := ((Support.thetaSystem n).proper w).asPre

def evaluate (f : V.Hom R.obj X) : NatMap (boundary w) (P.nerve X) :=
  R.iso.to.seq (P.map f)

theorem post (f : V.Hom R.obj X) (g : V.Hom X Y) :
    R.evaluate (V.mul f g) = (R.evaluate f).seq (P.map g) :=
  NatMap.ext fun a => (V.assoc (R.iso.to.app a) f g).symm

def realize (p : NatMap (boundary w) (P.nerve X)) : V.Hom R.obj X :=
  (h.full (R.iso.inv.seq p)).choose

theorem represents (p : NatMap (boundary w) (P.nerve X)) :
    R.evaluate (R.realize h p) = p := by
  unfold evaluate realize
  rw [(h.full _).choose_spec]
  exact NatMap.ext fun a => congrArg p.app (R.iso.left a)

include h in
theorem injective : Function.Injective (@evaluate n V P w X R) := by
  intro f g e
  apply h.faithful
  refine NatMap.ext fun a => ?_
  exact (congrArg (P.map f).app (R.iso.right a)).symm.trans
    ((congrArg (fun p : NatMap (boundary w) (P.nerve X) => p.app (R.iso.inv.app a)) e).trans
      (congrArg (P.map g).app (R.iso.right a)))

def into (D : P.Ball w) : V.Hom R.obj (P.shape w) :=
  R.realize h (((Support.thetaSystem n).proper w).embed.seq D.iso.to)

theorem evaluates_into (D : P.Ball w) :
    R.evaluate (R.into h D) = ((Support.thetaSystem n).proper w).embed.seq D.iso.to :=
  R.represents h _

variable (d : GlobeFaces (Support.thetaSystem n) z w)

def face (e : Bool) : V.Hom (P.shape z) R.obj :=
  R.iso.to.app ⟨d.face e,((Support.thetaSystem n).proper_iff _).mpr (d.misses e)⟩

theorem evaluates_face (e : Bool) (f : V.Hom R.obj X) :
    (d.leg e).seq (R.evaluate f) = yoneda (P.nerve X) (V.mul (R.face d e) f) :=
  NatMap.ext fun a => (R.evaluate f).natural a
    ⟨d.face e,((Support.thetaSystem n).proper_iff _).mpr (d.misses e)⟩

theorem face_into (D : P.Ball w) (e : Bool) :
    V.mul (R.face d e) (R.into h D) = P.on (d.face e) := by
  let a : (boundary w).obj z :=
    ⟨d.face e,((Support.thetaSystem n).proper_iff _).mpr (d.misses e)⟩
  exact (congrArg (fun p : NatMap (boundary w) (P.nerve (P.shape w)) => p.app a)
    (R.evaluates_into h D)).trans (D.action _)

end
end WeakUnits.StrictTower.Tests.Shell
