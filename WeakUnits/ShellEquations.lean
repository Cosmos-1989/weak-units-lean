module
public import WeakUnits.ShellGluing

@[expose] public section

/-! # Parallelism as equality after precomposition with a strict boundary inclusion -/
namespace WeakUnits.StrictTower.Tests.Shell
open Theta Theta.Site
noncomputable section
variable {n : Nat} {V : Cartesian} {P : Tests V n} {v w z u : (theta n).Obj}
    {X Y : V.Obj} (R : P.Shell w) (h : P.ForFaces u v)

theorem agreeing (D : P.Ball w) (p : Bool → V.Hom (P.shape w) X) :
    V.mul (R.into h D) (p false) = V.mul (R.into h D) (p true) ↔
      Parallel (P := P) (z := w) p := by
  have value {x} (a : (boundary w).obj x) (e) :
      (R.evaluate (V.mul (R.into h D) (p e))).app a = V.mul (P.on a.val) (p e) := by
    rw [post,R.evaluates_into]
    exact congrArg (fun f => V.mul f (p e)) (D.action _)
  constructor
  · intro k x f l
    let a : (boundary w).obj x := ⟨f,((Support.thetaSystem n).proper_iff _).mpr l⟩
    exact (value a false).symm.trans ((congrArg (fun q => (R.evaluate q).app a) k).trans
      (value a true))
  intro k
  exact R.injective h (NatMap.ext fun a => (value a false).trans
    ((k a.val (((Support.thetaSystem n).proper_iff _).mp a.property)).trans
      (value a true).symm))

theorem empty {x : (theta n).Obj} (a : (boundary (theta n).pt).obj x) : False := by
  apply ((Support.thetaSystem n).proper_iff _).mp a.property
  obtain ⟨q⟩ := (Collapse.thetaClosed n).connected (theta n).pt x
  exact Collapse.active_of_split _ ⟨q,((theta n).unique _).trans ((theta n).unique _).symm⟩

include h in
theorem initial (B : P.Shell (theta n).pt) (X : V.Obj) :
    ∃ f : V.Hom B.obj X, ∀ g, g = f := by
  let p : NatMap (boundary (theta n).pt) (P.nerve X) :=
    ⟨fun a => (empty a).elim,fun _ a => (empty a).elim⟩
  exact ⟨B.realize h p,fun g => B.injective h (NatMap.ext (fun a => (empty a).elim))⟩

variable (d : GlobeFaces (Support.thetaSystem n) z w) (D : P.Ball w)

theorem compatible (f : V.Hom R.obj X) (b : V.Hom (P.shape w) Y) (p : V.Hom X Y) :
    V.mul (R.into h D) b = V.mul f p ↔
      ∀ e, V.mul (P.on (d.face e)) b = V.mul (V.mul (R.face d e) f) p := by
  have l (e) : V.mul (R.face d e) (V.mul (R.into h D) b) =
      V.mul (P.on (d.face e)) b := by rw [← V.assoc,R.face_into]
  exact ⟨fun k e => (l e).symm.trans ((congrArg (V.mul (R.face d e)) k).trans
    (V.assoc _ _ _).symm),fun k => R.unique h d fun e =>
      (l e).trans ((k e).trans (V.assoc _ _ _))⟩

end
end WeakUnits.StrictTower.Tests.Shell
