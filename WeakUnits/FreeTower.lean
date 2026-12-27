module
public import WeakUnits.RestrictedPresentation
public import WeakUnits.IntrinsicPasting

@[expose] public section

/-! # Comparing arbitrary free strict skeletons simultaneously in all dimensions -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

/-- The generators, the allowed boundaries and three successive free
extensions in strict Θ₄ nerves. No cell expressions or normal forms are
part of the input. -/
structure FreeTower where
  O : Type
  E : Type
  I : Type
  J : Type
  a : E → Bool → O
  L : SetPre (theta 4)
  l : NatMap (discrete (theta 4) O) L
  t : E → L.obj disk₁
  paths : Free faces₁ l t a
  b : I → Bool → L.obj disk₁
  pos : Positive faces₁ l b
  H : SetPre (theta 4)
  m : NatMap L H
  s : I → H.obj disk₂
  plane : Free faces₂ m s b
  c : J → Bool → H.obj disk₂
  adm : Admissible row faces₂ l m c
  T : SetPre (theta 4)
  k : NatMap H T
  u : J → T.obj disk₃
  space : Free faces₃ k u c

namespace FreeTower
variable (X : FreeTower)

def pathsIso : StepComparison (stageOne X.a).first X.l X.t (SetIso.refl (stageOne X.a).zero) :=
  StepComparison.obtainIso _ faces₁ _ (stageOne X.a).strict_one (first_sides X.a) X.paths

theorem newPos : Positive faces₁ (stageOne X.a).first.inc
    (fun i e => X.pathsIso.target.to.app (X.b i e)) :=
  push_positive X.pathsIso.target (show X.l.seq X.pathsIso.target.to = (stageOne X.a).first.inc from
    X.pathsIso.square) X.pos

def planeIso : StepComparison (stageTwo X.newPos).second X.m X.s X.pathsIso.target :=
  StepComparison.obtainIso _ faces₂ _ (stageTwo X.newPos).strict_two
    (second_sides X.newPos) X.plane

theorem newAdm : Admissible row faces₂ (stageTwo X.newPos).first.inc
    (stageTwo X.newPos).second.inc (fun i e => X.planeIso.target.to.app (X.c i e)) :=
  push_admissible X.pathsIso.target X.planeIso.target
    (show X.l.seq X.pathsIso.target.to = (stageTwo X.newPos).first.inc from X.pathsIso.square)
    X.planeIso.square X.adm

def model : Computad (volume (C := stageTwo X.newPos) X.newAdm) :=
  stageThree (C := stageTwo X.newPos) X.newAdm

def spaceIso : StepComparison X.model.third X.k X.u X.planeIso.target :=
  StepComparison.obtainIso _ faces₃ _ X.model.strict_three
    (third_sides (C := stageTwo X.newPos) X.newAdm) X.space

end FreeTower

end
end WeakUnits.Rewriting
