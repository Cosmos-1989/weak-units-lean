module
public import WeakUnits.CoherentMotion
public import WeakUnits.DegeneracyAttachment

@[expose] public section

/-! # Extending the contraction to the next horizontal skeleton -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

namespace One
variable {H : Motion X k} (R : One H)

def fresh (u : Surjections m k) : PartialMap (line (Pasting.full (X.obj k))) (X.obj m) where
  val y _ := (X.act u.val).app (R.hom.run y.1 y.2)
  natural f y _ := (congrArg (X.act u.val).app (R.hom.natural f y.1 y.2)).trans
    ((X.act u.val).natural f _)

theorem enlarge (m : Nat) : ∃ t, (glue X m k).Extends (H.run m) (R.fresh (m := m)) t := by
  have i : Pasting.Below (line (low X k k)) (line (Pasting.full _)) := fun _ _ => trivial
  have h : (glue X m k).Agrees i (H.run m) R.fresh := by
    intro n u y hy
    exact (H.deg u.val u.property y.1 hy y.2).trans
      (congrArg (X.act u.val).app (R.old y.1 hy y.2).symm)
  obtain ⟨v,w,_⟩ := (glue X m k).pushout i _ _ h
  exact ⟨v,w⟩

def run (m) := (R.enlarge m).choose

theorem agreement (x : (X.obj m).obj n) (h : (low X m k).has x) (t : Arrow n 1) :
    (R.run m).val (x,t) ((glue X m k).old _ h) = (H.run m).val (x,t) h :=
  (R.enlarge m).choose_spec.1 (x,t) h

theorem attach (u : Arrow m k) (g : Onto u) (x : (X.obj k).obj n) (t : Arrow n 1) :
    (R.run m).val ((X.act u).app x,t) ((glue X m k).land ⟨u,g⟩ (x,t) trivial) =
      (X.act u).app (R.hom.run x t) :=
  (R.enlarge m).choose_spec.2 ⟨u,g⟩ (x,t) trivial

def next : Motion X (k+1) where
  run := R.run
  base := by
    intro m n x h t
    by_cases g : (low X m k).has x
    · exact (congrArg (initial X m).app (R.agreement x g t)).trans (H.base x g t)
    obtain ⟨y,u,_,w,rfl⟩ := Skeleta.generate (X := row X n) h g
    exact (congrArg (initial X m).app (R.attach u w y t)).trans
      ((init_act w _).trans ((R.base y t).trans (init_act w y).symm))
  start := by
    intro m n x h
    by_cases g : (low X m k).has x
    · exact (R.agreement x g _).trans (H.start x g)
    obtain ⟨y,u,_,w,rfl⟩ := Skeleta.generate (X := row X n) h g
    exact (R.attach u w y _).trans ((congrArg (X.act u).app (R.hom.start y)).trans (proj_act w y).symm)
  finish := by
    intro m n x h
    by_cases g : (low X m k).has x
    · exact (R.agreement x g _).trans (H.finish x g)
    obtain ⟨y,u,_,w,rfl⟩ := Skeleta.generate (X := row X n) h g
    exact (R.attach u w y _).trans (congrArg (X.act u).app (R.hom.finish y))
  deg := by
    intro a m n v p x h t
    by_cases g : (low X m k).has x
    · exact (R.agreement _ (stable v g) t).trans ((H.deg v p x g t).trans
        (congrArg (X.act v).app (R.agreement x g t).symm))
    obtain ⟨y,u,_,w,rfl⟩ := Skeleta.generate (X := row X n) h g
    have a := congrArg (X.act v).app (R.attach u w y t)
    refine Eq.trans ?_ (a.trans (X.comp v u (R.hom.run y t))).symm
    have r (z : (X.obj _).obj n) (e : z = (X.act (v.comp u)).app y)
        (b : (low X _ (k+1)).has z) :
        (R.run _).val (z,t) b = (X.act (v.comp u)).app (R.hom.run y t) := by
      subst z
      exact R.attach _ (compose w p) y t
    exact r _ (X.comp v u y) _

end One

end
end Constant

end Bisimplex
end WeakUnits.Theta
