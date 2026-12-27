module
public import WeakUnits.SmallToLargeSections

@[expose] public section

/-! # Lifting a homotopy with prescribed starting end and prescribed subcomplex -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {D : Space.{z} n}
    {f : Hom X Y} {i : Fin 2} {S : Part B}

structure Data (B : Space.{w} n) (f : Hom X Y) (i : Fin 2) where
  start : Hom B X
  path : Hom (cylinder B) Y
  e : start.comp f = evaluate path i

namespace Data
variable (d : Data B f i)

def pull (s : Hom D B) : Data D f i :=
  ⟨s.comp d.start,(cyl s).comp d.path,congrArg (Hom.comp s) d.e⟩

def Fits (g : Hom (cylinder B) X) :=
  evaluate g i = d.start ∧ g.comp f = d.path

variable (g : Hom (cylinder S.obj) X) (h : (d.pull (incl S)).Fits g)

def patch (x : B.pt p k) (t : Delta k 1) : X.pt p k :=
  if a : S.has x then g.app (t,⟨x,a⟩) else d.start.app x

theorem side (x : S.obj.pt p k) (t : Delta k 1) : d.patch g x.val t = g.app (t,x) :=
  dite_eq_left x.property

include h in
theorem base (x : B.pt p k) : d.patch g x (atTime i k) = d.start.app x := by
  unfold patch
  split
  · exact app_eq h.1 ⟨x,by assumption⟩
  rfl

def initial (h : (d.pull (incl S)).Fits g) : Hom (tube S i).obj X where
  app x := d.patch g x.val.2 x.val.1
  nat := by
    rintro p q k l a s ⟨⟨t,x⟩,e⟩
    change S.has x ∨ t = atTime i l at e
    change d.patch g (B.res a s x) (s.comp t) = X.res a s (d.patch g x t)
    rcases e with e|rfl
    · exact (d.side g (S.obj.res a s ⟨x,e⟩) _).trans
        ((g.nat a s (t,⟨x,e⟩)).trans (congrArg (X.res a s) (d.side g ⟨x,e⟩ t).symm))
    exact (d.base g h _).trans
      ((d.start.nat a s x).trans (congrArg (X.res a s) (d.base g h x).symm))

include h in
theorem commutes : (d.initial g h).comp f = (incl _).comp d.path := by
  apply Hom.ext
  rintro p k ⟨⟨t,x⟩,e⟩
  change S.has x ∨ t = atTime i k at e
  rcases e with a|rfl
  · exact (congrArg f.app (d.side g ⟨x,a⟩ t)).trans (app_eq h.2 (t,⟨x,a⟩))
  exact (congrArg f.app (d.base g h x)).trans (app_eq d.e x)

def Solution (g : Hom (cylinder S.obj) X) :=
  ∃ v : Hom (cylinder B) X, d.Fits v ∧ (cyl (incl S)).comp v = g

include h in
theorem solve (u : Lift (tube S i) f) : d.Solution g := by
  obtain ⟨v,a,b⟩ := u (d.initial g h) d.path (d.commutes g h)
  refine ⟨v,⟨Hom.ext fun x => (app_eq a ⟨(atTime i _,x),.inr rfl⟩).trans (d.base g h x),b⟩,?_⟩
  exact Hom.ext fun x => (app_eq a ⟨(x.1,x.2.val),.inl x.2.property⟩).trans (d.side g x.2 x.1)

end Data

end
end WeakUnits.Rezk.Kan
