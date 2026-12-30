module
public import WeakUnits.ShellMaps

@[expose] public section

/-! # Strict boundary functors classify pairs agreeing on all proper faces -/
namespace WeakUnits.StrictTower.Tests.Shell
open Theta Theta.Site
noncomputable section
variable {n : Nat} {V : Cartesian} {P : Tests V n} {v w z u : (theta n).Obj}
    {X Y : V.Obj} (R : P.Shell w) (h : P.ForFaces u v)

variable (d : GlobeFaces (Support.thetaSystem n) z w)

def Parallel (p : Bool → V.Hom (P.shape z) X) : Prop :=
  ∀ {a} (q : (theta n).hom a z), ¬ (Support.thetaSystem n).active q →
    V.mul (P.on q) (p false) = V.mul (P.on q) (p true)

theorem parallel (f : V.Hom R.obj X) :
    Parallel (P := P) (z := z) (fun b => V.mul (R.face d b) f) := by
  intro a q l
  have k := congrArg (fun r : NatMap ((Support.thetaSystem n).proper z).asPre (boundary w) =>
    (R.evaluate f).app (r.app ⟨q,((Support.thetaSystem n).proper_iff _).mpr l⟩)) d.common
  have b (e) := congrArg (fun p : NatMap (yo z) (P.nerve X) => p.app q)
    (R.evaluates_face d e f)
  exact (b false).symm.trans (k.trans (b true))

include h in
theorem unique {f g : V.Hom R.obj X}
    (e : ∀ b, V.mul (R.face d b) f = V.mul (R.face d b) g) : f = g := by
  apply R.injective h
  refine NatMap.ext fun {x} a => ?_
  obtain ⟨b,q,k⟩ := d.cover a.val (((Support.thetaSystem n).proper_iff _).mp a.property)
  have r : (d.leg b).app q = a := Subtype.ext k
  have l : (d.leg b).seq (R.evaluate f) = (d.leg b).seq (R.evaluate g) := by
    rw [R.evaluates_face,R.evaluates_face,e b]
  rw [← r]
  exact congrArg (fun p : NatMap (yo z) (P.nerve X) => p.app q) l

include h R d in
theorem glue (p : Bool → V.Hom (P.shape z) X) (s : Parallel (P := P) (z := z) p) :
    ∃ f : V.Hom R.obj X, (∀ b, V.mul (R.face d b) f = p b) ∧
      ∀ g : V.Hom R.obj X, (∀ b, V.mul (R.face d b) g = p b) → g = f := by
  obtain ⟨t,k,_⟩ := d.pushout (fun b => yoneda (P.nerve X) (p b))
    (NatMap.ext (fun a => s a.val (((Support.thetaSystem n).proper_iff _).mp a.property)))
  have l (b) : V.mul (R.face d b) (R.realize h t) = p b := by
    have m := R.evaluates_face d b (R.realize h t)
    rw [R.represents h t,k b] at m
    exact ((P.nerve X).ident _).symm.trans
      ((congrArg (fun a : NatMap (yo z) (P.nerve X) => a.app ((theta n).unit z)) m.symm).trans
        ((P.nerve X).ident _))
  exact ⟨R.realize h t,l,fun g a => R.unique h d fun b => (a b).trans (l b).symm⟩

end
end WeakUnits.StrictTower.Tests.Shell
