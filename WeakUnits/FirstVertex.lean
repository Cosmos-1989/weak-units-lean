module
public import WeakUnits.DiagonalKan
public import WeakUnits.DiagonalDescent
public import WeakUnits.TwoEndedLift

@[expose] public section

/-! # Horizontal degeneracies of a bisimplicial set and their first vertex -/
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

def initial (X : Pre delta) (m) : Map (X.obj m) (X.obj 0) := X.act (Arrow.pick 0)
def repeats (X : Pre delta) (m) : Map (X.obj 0) (X.obj m) := X.act (Arrow.drop m)
def project (X : Pre delta) (m) := (initial X m).thenMap (repeats X m)

theorem start (y : (X.obj 0).obj n) :
    (initial X m).app ((repeats X m).app y) = y :=
  (X.comp (Arrow.pick 0) (Arrow.drop m) y).trans ((congrArg (fun f => (X.act f).app y)
    (show (Arrow.pick 0).comp (Arrow.drop m) = Arrow.ident 0 from Arrow.ext fun _ hi =>
      (Nat.eq_zero_of_le_zero hi).symm)).trans (X.ident _))

theorem over (y : (X.obj m).obj n) :
    (initial X m).app ((project X m).app y) = (initial X m).app y := start _

theorem first {u : Arrow k m} (w : Onto u) : (Arrow.pick 0).comp u = Arrow.pick 0 := by
  obtain ⟨s,e⟩ := w
  have t : (s.comp u).first = 0 := congrArg Arrow.first e
  exact Arrow.ext fun _ h => Nat.eq_zero_of_le_zero
    (Nat.le_trans (u.low _ (s.bound 0 (Nat.zero_le _))) (Nat.le_of_eq t))

theorem init_act {u : Arrow k m} (w : Onto u) (x : (X.obj m).obj n) :
    (initial X k).app ((X.act u).app x) = (initial X m).app x :=
  (X.comp (Arrow.pick 0) u x).trans (congrArg (fun t => (X.act t).app x) (first w))

theorem proj_act {u : Arrow k m} (w : Onto u) (x : (X.obj m).obj n) :
    (project X k).app ((X.act u).app x) = (X.act u).app ((project X m).app x) :=
  (congrArg (repeats X k).app (init_act w x)).trans (X.comp u (Arrow.drop m) _).symm

def low (X : Pre delta) (m k : Nat) : Sub (X.obj m) where
  has := fun {n} t => (sk (row X n) k).has t
  stable := by
    rintro n a u _ ⟨l,g,v,t,rfl⟩
    exact ⟨l,g,v,_,((X.act v).natural u _)⟩

theorem stable (u : Arrow a m) {x : (X.obj m).obj n} (h : (low X m k).has x) :
    (low X a k).has ((X.act u).app x) := (sk (row X n) k).stable u h

theorem reflect {u : Arrow a m} (w : Onto u) (x : (X.obj m).obj n) :
    (low X a k).has ((X.act u).app x) ↔ (low X m k).has x := by
  refine ⟨?_,stable u⟩
  obtain ⟨s,m⟩ := w
  intro h
  have e := stable (X := X) s h
  have t : (X.act s).app ((X.act u).app x) = x :=
    (X.comp s u x).trans ((congrArg (fun v => (X.act v).app x) m).trans (X.ident _))
  exact (congrArg (low _ _ _).has t).mp e

theorem compose {u : Arrow a m} {v : Arrow b a} (w : Onto u) (h : Onto v) : Onto (v.comp u) := by
  obtain ⟨s,e⟩ := w
  obtain ⟨t,f⟩ := h
  exact ⟨s.comp t,(congrArg (fun p => (s.comp p).comp u) f).trans e⟩

end
end Constant

end Bisimplex
end WeakUnits.Theta
