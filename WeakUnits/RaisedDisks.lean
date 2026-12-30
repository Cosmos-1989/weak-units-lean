module
public import WeakUnits.LowRepresentable
public import WeakUnits.StrictThreeFaces

@[expose] public section

/-! # Strict disks and their actual boundary categories on the raised site -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
namespace Tests
variable {n : Nat} {V : Cartesian} {P : Tests V n}

/-- The coordinate isomorphism remembers which strict map a section represents. -/
structure Ball (P : Tests V n) (w : (theta n).Obj) where
  iso : SetIso (yo w) (P.nerve (P.shape w))
  action : ∀ {x} (a : (theta n).hom x w), iso.to.app a = P.on a

structure Shell (P : Tests V n) (w : (theta n).Obj) where
  obj : V.Obj
  iso : SetIso ((Support.thetaSystem n).proper w).asPre (P.nerve obj)

def raisedBall (z : (theta n).Obj) :
    (shapes n).raised.Ball ((Reduction.top n).i.obj z) where
  iso := (Reduction.lowRepresentable (Reduction.inclusion n) z).trans
    (((description n).represented ((Reduction.top n).r.obj _)).pull (Reduction.top n).r)
  action a := (description n).represented_on ((Reduction.top n).r.map a)

def raisedShell {z : (theta n).Obj} {w : (theta (n+1)).Obj}
    (d : GlobeFaces (Support.thetaSystem (n+1)) ((Reduction.top n).i.obj z) w) :
    (shapes n).raised.Shell ((Reduction.top n).i.obj z) :=
  let h := (density n).presents _ (GlobeFaces.strict_rim d)
  ⟨h.choose,(Reduction.lowerRim n z).trans
    ((Classical.choice h.choose_spec).pull (Reduction.top n).r)⟩

namespace Ball
variable {w : (theta n).Obj} (D : P.Ball w) {X : V.Obj}

theorem evaluates (t : V.Hom (P.shape w) X) :
    D.iso.to.seq (P.map t) = yoneda (P.nerve X) t :=
  NatMap.ext fun a => congrArg (fun f => V.mul f t) (D.action a)

theorem names {f g : V.Hom (P.shape w) X}
    (e : D.iso.to.seq (P.map f) = D.iso.to.seq (P.map g)) : f = g := by
  rw [D.evaluates,D.evaluates] at e
  exact ((P.nerve X).ident f).symm.trans
    ((congrArg (fun q : NatMap (yo w) (P.nerve X) => q.app ((theta n).unit w)) e).trans
      ((P.nerve X).ident g))

end Ball

end Tests
end
end WeakUnits.StrictTower
