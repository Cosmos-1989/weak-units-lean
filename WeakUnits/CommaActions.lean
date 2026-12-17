module
public import WeakUnits.PositiveDerived
public import WeakUnits.BarMaps

@[expose] public section

/-! # Contravariant action on the positive comma categories and their categories of elements -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

def prepend (W : Wide C) (u : C.hom x y) : Ordinary.Fun (comma W y) (comma W x) where
  obj p := ⟨p.1,C.mul u p.2⟩
  map f := ⟨f.val,f.pos,(C.assoc _ _ _).trans (congrArg (C.mul u) f.triangle)⟩
  one _ := Over.ext rfl
  mul _ _ := Over.ext rfl

def precompose (u : C.hom x y) : Bar.Diagram.Hom (diagram P y) (diagram P x) where
  idx := prepend W u
  val _ := Pasting.identity _
  natural _ _ := rfl

theorem points_equal {a b : (diagram P x).Point n}
    (e : a.idx.1 = b.idx.1) (h : HEq a.idx.2 b.idx.2) (g : HEq a.val b.val) : a = b := by
  have q : a.idx = b.idx := Sigma.ext e h
  cases a
  cases b
  cases q
  cases eq_of_heq g
  rfl

theorem arrows_equal {a b c d : (diagram P x).Point n} (u : a = c) (v : b = d)
    (f : (diagram P x).Arr a b) (g : (diagram P x).Arr c d)
    (h : HEq f.val.val g.val.val) : HEq f g := by
  subst c d
  exact heq_of_eq (Subtype.ext (Over.ext (eq_of_heq h)))

theorem one_comma (x : C.Obj) (n) :
    (precompose P (C.unit x)).atLevel n = Bar.ident ((diagram P x).elements n) := by
  have e (t : (diagram P x).Point n) : ((precompose P (C.unit x)).atLevel n).obj t = t :=
    points_equal P rfl (heq_of_eq (C.left _)) HEq.rfl
  exact Bar.fun_ext e (fun a b g => arrows_equal P (e a) (e b) _ _ HEq.rfl)

theorem mul_comma (u : C.hom x y) (v : C.hom y z) (n) :
    Bar.seq ((precompose P v).atLevel n) ((precompose P u).atLevel n) =
      (precompose P (C.mul u v)).atLevel n := by
  have e (t : (diagram P z).Point n) :
      ((precompose P u).atLevel n).obj (((precompose P v).atLevel n).obj t) =
        ((precompose P (C.mul u v)).atLevel n).obj t :=
    points_equal P rfl (heq_of_eq (C.assoc u v _).symm) HEq.rfl
  exact Bar.fun_ext e (fun a b g => arrows_equal P (e a) (e b) _ _ HEq.rfl)

def bar : Pre C where
  obj x := (diagram P x).hocolim
  act u := (precompose P u).induce
  ident := by
    intro x n t
    exact congrArg (fun f => t.post f) (one_comma P x n)
  comp := by
    intro x y z n u v t
    exact congrArg (fun f => t.post f) (mul_comma P u v n)

noncomputable def project : Transform (bar P) (F.lan P) where
  val := F.compare P
  natural := by
    intro x y n f p
    let t := p.obj 0 (Nat.zero_le _)
    exact (F.pre_place P f t.idx.2 t.val).symm

end Forms
end Positive
end WeakUnits.Theta
