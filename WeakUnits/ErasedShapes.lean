module
public import WeakUnits.PaddedShape

@[expose] public section

/-! # Deleting repeated outer vertices functorially on a representable slice -/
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

namespace Repetition

abbrev Term (S : Shape C) := Entry (outer C) S
abbrev CatAt (S : Shape C) := over (outer C) S

variable {a b c : Term S}
abbrev shape (a : Term S) : Shape C := a.src
abbrev arrow (a : Term S) : Hom (shape a) S := a.arrow
abbrev leg (f : a.To b) : Hom (shape a) (shape b) := f.leg

def base (a : Term S) : Shape C := (forms C).dest a.arrow
def contraction (a : Term S) : Hom (shape a) (base a) := (forms C).head a.arrow
def tailMap (a : Term S) : Hom (base a) S := (forms C).leg a.arrow

theorem deleted (a : Term S) : Compressed (contraction a) := compressed ((forms C).normal _)
theorem rises (a : Term S) : Increasing (tailMap a).outer := ((forms C).allowed a.arrow).1
theorem factors (a : Term S) : mul (contraction a) (tailMap a) = arrow a := (forms C).factor _

def core (a : Term S) : Term S := ⟨base a,tailMap a,trivial⟩

theorem lower (f : a.To b) :
    ∃ g : Hom (base a) (base b), Increasing g.outer ∧
      mul (contraction a) g = mul (leg f) (contraction b) ∧ mul g (tailMap b) = tailMap a := by
  apply descended (deleted a) (rises a) (rises b)
  rw [Theta.assoc,factors,factors]
  exact f.comm

def image (f : a.To b) : Hom (base a) (base b) := (lower f).choose

theorem square (f : a.To b) :
    mul (contraction a) (image f) = mul (leg f) (contraction b) := (lower f).choose_spec.2.1

def via (f : a.To b) : (core a).To (core b) :=
  ⟨image f,⟨(lower f).choose_spec.1,fun _ _ _ => trivial⟩,(lower f).choose_spec.2.2⟩

theorem image_id (a : Term S) : image (Slice.unit a) = Theta.unit (base a) := by
  apply upper_cancel (deleted a)
  exact (square _).trans ((Theta.left _).trans (Theta.right _).symm)

theorem image_mul (f : a.To b) (g : b.To c) : image (f.mul g) = mul (image f) (image g) := by
  apply upper_cancel (deleted a)
  rw [square,← Theta.assoc,square,Theta.assoc,square]
  exact Theta.assoc _ _ _

def erase (S : Shape C) : Ordinary.Fun (CatAt S) (CatAt S) where
  obj := core
  map := via
  one a := Slice.To.ext (image_id a)
  mul f g := Slice.To.ext (image_mul f g)

def top (S : Shape C) : Term S := ⟨S,Theta.unit S,trivial⟩

def face (S : Shape C) : Bar.Change (erase S) (Bar.Diagram.constant (CatAt S) (top S)) where
  val a := ⟨tailMap a,⟨rises a,fun _ _ _ => trivial⟩,Theta.right _⟩
  natural f := Slice.To.ext ((lower f).choose_spec.2.2.trans (Theta.right _).symm)

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
