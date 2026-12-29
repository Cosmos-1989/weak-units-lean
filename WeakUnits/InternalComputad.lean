module
public import WeakUnits.InternalBoundaryTests

@[expose] public section

/-! # Free strict three-computads specified with their internal cells -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad
open Rewriting.Computad.HorizontalScreen

variable {O E I J : Type} {A B C : Three.Obj}

namespace Internal
variable {L H T : Three.Obj}

/-- Generators with their two parallel sides. All skeletons and all
maps involved in the universal properties are strict three-categories
and strict three-functors built by cartesian enrichment of sets. -/
structure Plane where
  O : Type
  E : Type
  I : Type
  D : Three.Obj
  v : O → (cells 3 0).obj D
  points : Discrete v
  a : E → Bool → O
  L : Three.Obj
  l : Three.Hom D L
  t : E → (cells 3 1).obj L
  paths : Generated (n := 3) 0 l t (fun i e => v (a i e))
  b : I → Bool → (cells 3 1).obj L
  positive : Positive l b
  H : Three.Obj
  m : Three.Hom L H
  s : I → (cells 3 2).obj H
  plane : Generated (n := 3) 1 m s b

/-- The third-dimensional generators are specified after the two-skeleton. -/
structure Computad extends Plane where
  J : Type
  c : J → Bool → (cells 3 2).obj H
  admissible : Admissible l m c
  T : Three.Obj
  k : Three.Hom H T
  u : J → (cells 3 3).obj T
  space : Generated (n := 3) 2 k u c

namespace Computad
variable (P : Computad)

def tower : StrictTower.Computad.Tower where
  O := P.O
  E := P.E
  I := P.I
  J := P.J
  D := Discrete.model P.points
  a := P.a
  L := P.L
  l := P.l
  t i := (globular 3 1).name (P.t i)
  paths := (Discrete.first_iff P.points).mp P.paths
  b i e := (globular 3 1).name (P.b i e)
  positive := (positive_iff _ _ _).mp P.positive
  H := P.H
  m := P.m
  s i := (globular 3 2).name (P.s i)
  plane := Globes.plane.mp P.plane
  c i e := (globular 3 2).name (P.c i e)
  admissible := (admissible_iff _ _ _ _).mp P.admissible
  T := P.T
  k := P.k
  u i := (globular 3 3).name (P.u i)
  space := Globes.space.mp P.space

abbrev partitions : Rewriting.FreeTower := P.tower.partitionTower

theorem theorem_1_3 :
    GlobularTest.Pastes (Support.thetaSystem 4) disk₁ (StrictTower.Computad.test.map P.l)
      (fun i => (globular 3 1).name (P.t i)) ∧
    GlobularTest.Pastes (Support.thetaSystem 4) disk₂ (StrictTower.Computad.test.map P.m)
      (fun i => (globular 3 2).name (P.s i)) ∧
    GlobularTest.Pastes (Support.thetaSystem 4) disk₃ (StrictTower.Computad.test.map P.k)
      (fun i => (globular 3 3).name (P.u i)) := P.tower.theorem_1_3

end Computad

end Internal
end
end WeakUnits.StrictTower.Globes
