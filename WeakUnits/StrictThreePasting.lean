module
public import WeakUnits.StrictThreeAdjoinings

@[expose] public section

/-! # Pasting for computads freely adjoined among strict three-categories -/
namespace WeakUnits.StrictTower.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting.Computad Rewriting.Computad.HorizontalScreen
noncomputable section
variable {O E I J : Type}

theorem change_source {C : Cat} {S : Support C} {B A K : SetPre C} {z : C.Obj}
    {l : NatMap A K} {t : I → K.obj z} (e : SetIso B A)
    (p : GlobularTest.Pastes S z (e.to.seq l) t) : GlobularTest.Pastes S z l t := by
  have range {x} (u : K.obj x) : (∃ v, l.app v = u) ↔ ∃ v, (e.to.seq l).app v = u := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨e.inv.app v,congrArg l.app (e.right v)⟩
    rintro ⟨v,rfl⟩
    exact ⟨e.to.app v,rfl⟩
  refine ⟨?_,fun i f => (range _).trans (p.boundary i f),p.separate,?_⟩
  · intro x u v h
    apply (DimensionChange.BijAt.iso e.symm x).1
    exact p.lower x ((congrArg l.app (e.right u)).trans
      (h.trans (congrArg l.app (e.right v)).symm))
  obtain ⟨A,r,q⟩ := p.segal
  exact ⟨A,fun u => (r u).trans (or_congr (range u).symm Iff.rfl),q⟩

/-- No presentation or choice of normal form is required for any of the skeletons. -/
structure Tower where
  O : Type
  E : Type
  I : Type
  J : Type
  D : Points O
  a : E → Bool → O
  L : Three.Obj
  l : Three.Hom D.obj L
  t : E → Cell disk₁ L
  paths : D.Creates l t a
  b : I → Bool → Cell disk₁ L
  positive : Positive D l b
  H : Three.Obj
  m : Three.Hom L H
  s : I → Cell disk₂ H
  plane : test.Adjoins faces₂ m s b
  c : J → Bool → Cell disk₂ H
  admissible : Admissible D l m c
  T : Three.Obj
  k : Three.Hom H T
  u : J → Cell disk₃ T
  space : test.Adjoins faces₃ k u c

namespace Tower
variable (X : Tower)

def partitionTower : Rewriting.FreeTower where
  O := X.O
  E := X.E
  I := X.I
  J := X.J
  a := X.a
  L := test.nerve X.L
  l := X.D.start X.l
  t := X.t
  paths := X.D.creates_iff.mp X.paths
  b := X.b
  pos := (positive_iff _ _ _).mp X.positive
  H := test.nerve X.H
  m := test.map X.m
  s := X.s
  plane := X.plane.free second_tests
  c := X.c
  adm := (admissible_iff _ _ _ _).mp X.admissible
  T := test.nerve X.T
  k := test.map X.k
  u := X.u
  space := X.space.free third_tests

theorem theorem_1_3 :
    GlobularTest.Pastes (Support.thetaSystem 4) disk₁ (test.map X.l) X.t ∧
    GlobularTest.Pastes (Support.thetaSystem 4) disk₂ (test.map X.m) X.s ∧
    GlobularTest.Pastes (Support.thetaSystem 4) disk₃ (test.map X.k) X.u :=
  ⟨change_source X.D.chart ((Rewriting.IntrinsicTower.tower.first _ _ X.a).2 _ _
    X.partitionTower.paths),
    (second_attach X.paths X.positive).2 _ _ X.partitionTower.plane,
    (third_attach X.paths X.positive X.plane X.admissible).2 _ _ X.partitionTower.space⟩

end Tower

end
end WeakUnits.StrictTower.Computad
