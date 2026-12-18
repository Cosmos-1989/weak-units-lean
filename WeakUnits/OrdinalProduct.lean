module
public import WeakUnits.EndFubini
public import WeakUnits.MappingEnd

@[expose] public section

/-! # Strings in the rectangular product and its separate coordinates -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

def ord : Ordinary.Category.{0,0} where
  Obj := Nat
  Hom i j := {f : Arrow i j // Increasing f}
  one i := ⟨_,Increasing.ident i⟩
  mul f g := ⟨_,f.property.comp g.property⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def together (W : Wide C) : Ordinary.Fun (Bifunctor.Fubini.product ord (params W)) (params (inj W)) where
  obj a := a
  map f := ⟨(f.1.val,f.2.val),f.1.property,f.2.property⟩
  one _ := rfl
  mul _ _ := rfl

def separate (W : Wide C) : Ordinary.Fun (params (inj W)) (Bifunctor.Fubini.product ord (params W)) where
  obj a := a
  map f := (⟨f.val.1,f.property.1⟩,⟨f.val.2,f.property.2⟩)
  one _ := rfl
  mul _ _ := rfl

def row (W : Wide C) (i : Nat) : Index W (inj W) where
  obj x := (i,x)
  map f := (Arrow.ident i,f)
  ident _ := rfl
  comp _ _ := rfl
  keep h := ⟨Increasing.ident _,h⟩

def level (A : Space (inj W)) (i : Nat) := A.pull (row W i)

def iter (A B : Space (inj W)) : Bifunctor ord :=
  Bifunctor.Fubini.outer (Bifunctor.Fubini.restrict (Ran.mapping A B) (together W))

theorem iter_obj (A B : Space (inj W)) (i j : Nat) :
    (iter A B).obj i j = Ran.derived (level A j) (level B i) := rfl

def coordinates (A B : Space (inj W)) :
    SimpIso (Ran.derived A B)
      (Bifunctor.Fubini.restrict (Ran.mapping A B) (together W)).hoend where
  to := Bifunctor.Fubini.project _ _
  inv := Bifunctor.Fubini.project _ (separate W)
  left _ := rfl
  right _ := rfl

def fubini (A B : Space (inj W)) : SimpIso (Ran.derived A B) (iter A B).hoend :=
  (coordinates A B).seq (Bifunctor.Fubini.iso _)

end Row
end Positive
end WeakUnits.Theta
