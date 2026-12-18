module
public import WeakUnits.PrismHomotopy
public import WeakUnits.DiagonalDescent

@[expose] public section

/-! # The Čech diagram of a change of object space, formed by strict pullback -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

def atV (X : Pre (wreath C)) (A : Shape C) (i : Vtx A.len) :=
  X.act (vertex A i.val (Nat.le_of_lt_succ i.isLt))

theorem atV_act (f : Hom A S) (i : Vtx A.len) (t : (X.obj S).obj n) :
    (atV X A i).app ((X.act f).app t) = (atV X S (Ordinal.atVertex f.outer i)).app t :=
  (X.comp _ _ _).trans (congrArg (fun z => (X.act z).app t) (vertex_mul _ _ _))

structure Labels (S : Shape C) (n k : Nat) where
  val : (X.obj S).obj n
  tag : Vtx k → Vtx S.len → V.obj n
  atTag : ∀ i j, q.app (tag i j) = (atV X S j).app val

namespace Labels
variable {q}
theorem ext {x y : Labels q S n k} (h : x.val = y.val)
    (e : ∀ i j, x.tag i j = y.tag i j) : x = y := by
  cases x
  cases y
  cases h
  cases funext fun i => funext (e i)
  rfl

def along (u : Arrow m k) (t : Labels q S n k) : Labels q S n m :=
  ⟨t.val,fun i => t.tag (Ordinal.atVertex u i),fun i => t.atTag (Ordinal.atVertex u i)⟩

def vert (u : Arrow m n) (t : Labels q S n k) : Labels q S m k where
  val := (X.obj S).act u t.val
  tag i j := V.act u (t.tag i j)
  atTag i j := (q.natural u _).trans ((congrArg ((ob X).act u) (t.atTag i j)).trans
    ((atV X S j).natural u t.val).symm)

def hor (f : Hom A S) (t : Labels q S n k) : Labels q A n k where
  val := (X.act f).app t.val
  tag i j := t.tag i (Ordinal.atVertex f.outer j)
  atTag i j := (t.atTag i _).trans (atV_act f j t.val).symm

end Labels

def row (S : Shape C) (n : Nat) : Simp where
  obj := Labels q S n
  act := Labels.along
  ident _ := rfl
  comp _ _ _ := rfl

def cech : Double (wreath C) where
  row := row q
  vert u := ⟨Labels.vert u,fun _ _ => rfl⟩
  hor f := ⟨Labels.hor f,fun _ _ => rfl⟩
  vid _ := Labels.ext ((X.obj _).ident _) (fun _ _ => V.ident _)
  hid _ := Labels.ext (X.ident _) (fun _ _ => rfl)
  vcomp u v _ := Labels.ext ((X.obj _).comp u v _) (fun _ _ => V.comp u v _)
  hcomp f g _ := Labels.ext (X.comp f g _) (fun _ _ => rfl)
  commute f u _ := Labels.ext ((X.act f).natural u _) (fun _ _ => rfl)

abbrev obj := (cech q).layer 0

def forget : Transform (obj q) X :=
  ⟨fun _ => ⟨fun x => x.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def projection : Transform (cech q).diagonal X :=
  ⟨fun _ => ⟨fun x => x.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem triangle : (cech q).includeZero.thenMap (projection q) = forget q := rfl

end Change

end
end Unital

end Positive
end WeakUnits.Theta
