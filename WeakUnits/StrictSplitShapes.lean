module
public import WeakUnits.StrictLabelDimension
public import WeakUnits.PrincipalReduction

@[expose] public section

/-! # Split strict functors and the canonical collapse of a labelled shape -/
namespace WeakUnits.StrictTower.Description
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {V : Cartesian} {n : Nat} (D : Description V n) {A B : V.Obj} {x y z : (theta n).Obj}

def Shrinks (q : V.Hom (D.shape x) (D.shape y)) :=
  ∃ s : V.Hom (D.shape y) (D.shape x), V.mul s q = V.one (D.shape y)

theorem shrink_iff (f : (theta n).hom x y) : D.Shrinks (D.on f) ↔ Split f := by
  constructor
  · rintro ⟨s,e⟩
    obtain ⟨r,rfl⟩ := D.on_full s
    exact ⟨r,D.on_faithful ((D.on_mul _ _).trans (e.trans (D.on_id y).symm))⟩
  rintro ⟨s,e⟩
  exact ⟨D.on s,(D.on_mul _ _).symm.trans ((congrArg D.on e).trans (D.on_id y))⟩

theorem shrink_cancel {p : V.Hom (D.shape x) (D.shape y)} (s : D.Shrinks p)
    {a b : V.Hom (D.shape y) A} (h : V.mul p a = V.mul p b) : a = b := by
  obtain ⟨q,e⟩ := s
  exact (V.left a).symm.trans (by rw [← e,V.assoc,h,← V.assoc,e,V.left])

theorem shape_effective (y : (theta n).Obj) : Dimension.Effective (D.tests.nerve (D.shape y)) :=
  Dimension.Effective.pull (Dimension.representable y) (D.represented y).symm

structure ReductionOf {V : Cartesian} {n : Nat} (D : Description V n)
    {A : V.Obj} {x : (theta n).Obj} (a : V.Hom (D.shape x) A) where
  shape : (theta n).Obj
  collapse : V.Hom (D.shape x) (D.shape shape)
  label : V.Hom (D.shape shape) A
  split : D.Shrinks collapse
  generators : D.OnGenerators label
  recovers : V.mul collapse label = a

theorem hasReduction (h : Dimension.Effective (D.tests.nerve A)) (a : V.Hom (D.shape x) A) :
    Nonempty (D.ReductionOf a) := by
  obtain ⟨y,p,b,u,v,e,_⟩ := h.reduce (z := x) a
  exact ⟨y,D.on p,b,(D.shrink_iff p).mpr u,(D.generators_iff _).mpr v,e⟩

namespace ReductionOf
variable {D} {a : V.Hom (D.shape x) A}

theorem uniq (r t : D.ReductionOf a) : r = t := by
  obtain ⟨y,p,b,s,u,e⟩ := r
  obtain ⟨z,q,c,k,v,f⟩ := t
  obtain ⟨i,rfl⟩ := D.on_full p
  obtain ⟨j,rfl⟩ := D.on_full q
  have g := (thetaClosed n).unique (X := D.tests.nerve A)
    ((D.shrink_iff i).mp s) ((D.shrink_iff j).mp k)
    (Dimension.on_generators ((D.generators_iff _).mp u))
    (Dimension.on_generators ((D.generators_iff _).mp v)) (e.trans f.symm)
  obtain ⟨rfl,l,m⟩ := g
  cases eq_of_heq l
  cases eq_of_heq m
  rfl

instance : Subsingleton (D.ReductionOf a) := ⟨uniq⟩

theorem principal (r : D.ReductionOf a) :
    V.mul (D.principal r.shape) r.label = V.mul (D.principal x) a := by
  have h : V.mul (D.principal x) r.collapse = D.principal r.shape := by
    obtain ⟨u,l⟩ := D.on_full r.collapse
    have e : D.Shrinks (D.on u) := l.symm ▸ r.split
    exact (congrArg (V.mul (D.principal x)) l.symm).trans
      ((D.active_iff_principal u).mp (active_of_split _ ((D.shrink_iff u).mp e)))
  rw [← h,V.assoc,r.recovers]

end ReductionOf

end
end WeakUnits.StrictTower.Description
