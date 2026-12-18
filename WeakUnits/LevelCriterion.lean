module
public import WeakUnits.DwyerKan
public import WeakUnits.LocalEquivalence

@[expose] public section

/-! # Essential surjectivity tested by the labels at a fixed globular level -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

open Theta.Positive.Outer (CompleteSegal ob)
open Theta.Positive.Realization (Pointwise)
open Pasting (Simp SimpIso HEquiv)
namespace Model
noncomputable section
variable {D : Type} {S' : Signature D d} {A : Layer S} {A' : Layer S'}
    {φ : FaceMap S S'} (p : Step φ A A')

structure Level (A : Layer S) (n : Nat) where
  target : B → Pre (theta n)
  label : ∀ a, A.X a → ((target a).obj (theta n).pt).obj 0

namespace Level
variable (U : Level A n) (V : Level A' n)

def Onto := ∀ a, Function.Surjective (U.label a)

def Detects (r : Parallel A) :=
  ∀ a x y, r a x y ↔ ((U.target a).obj (theta n).pt).cls (U.label a x) =
    ((U.target a).obj (theta n).pt).cls (U.label a y)

def Complete := ∀ a, CompleteSegal (U.target a)

def Arrow (_p : Step φ A A') := ∀ a, Transform (U.target a) (V.target (φ.map a))

variable {U V p} (f : Arrow U V p)
def Preserves := ∀ a x, ((f a).val _).app (U.label a x) = V.label _ (p.val a x)
def Equivalence := ∀ a, Pointwise (f a)

variable {U : Level A (n+1)} {V : Level A' (n+1)} (f : Arrow U V p)
    {r : Parallel A'}

theorem onto_iff (s : U.Onto) (t : V.Onto) (e : V.Detects r) (h : Preserves f) :
    (∀ a, Outer.DK.Essential (C := theta n) (f a)) ↔ p.OntoMod r := by
  constructor
  · intro w a y
    obtain ⟨z,l⟩ := w a (V.label _ y)
    obtain ⟨x,rfl⟩ := s a z
    exact ⟨x,(e _ _ _).mpr ((congrArg ((V.target _).obj _).cls (h a x).symm).trans l)⟩
  intro w a y
  obtain ⟨u,rfl⟩ := t _ y
  obtain ⟨x,l⟩ := w a u
  exact ⟨U.label a x,(congrArg ((V.target _).obj _).cls (h a x)).trans ((e _ _ _).mp l)⟩
end Level

end
end Model
end WeakUnits.Cells
