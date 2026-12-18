module
public import WeakUnits.PositiveTransfer
public import WeakUnits.TowerArrow
public import WeakUnits.RepresentativeFunctor

@[expose] public section

/-! # Strict functor and simultaneous positive span associated to a map of representatives -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

open Cells Computad.Ambient Theta.Positive
namespace Representative
variable {U : Representative X} {V : Representative Y} {W : Representative Z}
    {x : (theta 4).Obj} {m : Nat}

structure Morphism (U : Representative X) (V : Representative Y)
    extends Tower.Arrow U.tower V.tower

namespace Morphism
variable (p : Morphism U V) (q : Morphism V W)

def transfer : Transfer U.D V.D := ⟨p.gen,p.nerveMap,p.lower₃⟩

def strict : StrictMap U.model V.model := p.transfer.strictMap

def positive : Mor U.grids.discrete V.grids.discrete where
  val _ := ⟨fun t => ⟨p.nerveMap.app t.val,p.transfer.admissible t.val t.property⟩,fun _ _ => rfl⟩
  natural f _ t := Subtype.ext (p.nerveMap.natural f t.val)

theorem left_at (s : (U.tower.span.obj x).obj m) :
    (V.tower.span.toPi.val x).app ((p.spanMap.val x).app s) =
      p.nerveMap.app ((U.tower.span.toPi.val x).app s) :=
  congrArg (fun g : Transform U.tower.span V.tower.nerve.const => (g.val x).app s) p.left

def between : Mor U.bridge V.bridge where
  val x :=
    { app := fun t => ⟨(p.spanMap.val x).app t.val,by
        rw [p.left_at]
        exact p.transfer.admissible _ t.property⟩
      natural := fun f t => Subtype.ext ((p.spanMap.val x).natural f t.val) }
  natural f _ t := Subtype.ext (p.spanMap.natural f t.val)

theorem natural_left : p.between.seq V.left = U.left.seq p.positive :=
  Mor.ext fun _ _ s => Subtype.ext (p.left_at s.val)

theorem natural_right : p.between.seq V.right = U.right.seq (arrow (site 4) p.target) := rfl

theorem corresponds {t : U.D.nerve.obj x} {v : (X.obj x).obj 0} (e : U.Corresponds t v) :
    V.Corresponds (p.nerveMap.app t) ((p.target.val x).app v) := by
  obtain ⟨s,rfl,rfl⟩ := e
  exact ⟨(p.between.val x).app s,p.left_at s.val,rfl⟩
end Morphism
end Representative
end
end WeakUnits.Rewriting.Construction
