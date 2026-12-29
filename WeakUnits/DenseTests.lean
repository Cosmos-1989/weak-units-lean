module
public import WeakUnits.IteratedEnrichment
public import WeakUnits.StrictRepresentable
public import WeakUnits.NervePushout
public import WeakUnits.SimplicialLevels

@[expose] public section

/-! # Restricted Yoneda on a category of strict shapes -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

/-- A functor from theta to the category being tested. -/
structure Tests (V : Cartesian) (n : Nat) where
  shape : (theta n).Obj → V.Obj
  on : ∀ {x y}, (theta n).hom x y → V.Hom (shape x) (shape y)
  ident : ∀ x, on ((theta n).unit x) = V.one (shape x)
  comp : ∀ {x y z} (f : (theta n).hom x y) (g : (theta n).hom y z),
    on ((theta n).mul f g) = V.mul (on f) (on g)

namespace Tests
variable (P : Tests V n)

def nerve (T : V.Obj) : SetPre (theta n) where
  obj x := V.Hom (P.shape x) T
  res f a := V.mul (P.on f) a
  ident a := by rw [P.ident, V.left]
  comp f g a := by rw [P.comp, V.assoc]

def map (f : V.Hom X Y) : NatMap (P.nerve X) (P.nerve Y) where
  app a := V.mul a f
  natural _ _ := V.assoc _ _ _

end Tests

/-- A concrete model of the strict Segal presheaves, including all maps. -/
structure Description (V : Cartesian) (n : Nat) where
  view : V.Obj → SetPre (theta n)
  map : ∀ {X Y}, V.Hom X Y → NatMap (view X) (view Y)
  ident : ∀ {X x} (s : (view X).obj x), (map (V.one X)).app s = s
  comp : ∀ {X Y Z x} (f : V.Hom X Y) (g : V.Hom Y Z) (s : (view X).obj x),
    (map (V.mul f g)).app s = (map g).app ((map f).app s)
  faithful : ∀ {X Y} {f g : V.Hom X Y}, map f = map g → f = g
  full : ∀ {X Y} (p : NatMap (view X) (view Y)), ∃ f, map f = p
  strict : ∀ X, StrictSegal (Support.thetaSystem n) (view X)
  presents : ∀ K, StrictSegal (Support.thetaSystem n) K →
    ∃ X, Nonempty (SetIso K (view X))

/-- All properties needed to descend identities, composites, and functors. -/
structure Tests.Dense (P : Tests V n) : Prop where
  faithful : ∀ {X Y} {f g : V.Hom X Y}, P.map f = P.map g → f = g
  full : ∀ {X Y} (p : NatMap (P.nerve X) (P.nerve Y)), ∃ f, P.map f = p
  strict : ∀ X, StrictSegal (Support.thetaSystem n) (P.nerve X)
  presents : ∀ K, StrictSegal (Support.thetaSystem n) K →
    ∃ X, Nonempty (SetIso K (P.nerve X))

namespace Tests.Dense
variable {P : Tests V n} (h : P.Dense)
include h

theorem probe {f g : V.Hom X Y}
    (e : ∀ {x}, ∀ a : V.Hom (P.shape x) X, V.mul a f = V.mul a g) : f = g :=
  h.faithful (NatMap.ext e)

def lift (p : NatMap (P.nerve X) (P.nerve Y)) : V.Hom X Y := (h.full p).choose

theorem lift_app (p : NatMap (P.nerve X) (P.nerve Y)) {x}
    (a : V.Hom (P.shape x) X) : V.mul a (h.lift p) = p.app a :=
  congrArg (fun k : NatMap (P.nerve X) (P.nerve Y) => k.app a) (h.full p).choose_spec

end Tests.Dense

end
end WeakUnits.StrictTower
