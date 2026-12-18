module
public import WeakUnits.EnrichedMapping

@[expose] public section

/-! # Monic lifting tests for the free construction on simplicial presheaves -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

def Mono (a : Transform X Y) : Prop := ∀ x n, Function.Injective (@(a.val x).app n)

structure Test (C : Cat) where
  src : Pre C
  dst : Pre C
  inc : Transform src dst
  mono : Mono inc

def Lifts (i : Transform X Y) (p : Transform Z T) : Prop :=
  ∀ (f : Transform X Z) (g : Transform Y T), f.thenMap p = i.thenMap g →
    ∃ w : Transform Y Z, i.thenMap w = f ∧ w.thenMap p = g

def Extends (i : Transform X Y) (Z : Pre C) : Prop :=
  ∀ f : Transform X Z, ∃ w : Transform Y Z, i.thenMap w = f

def HomSet (X : Pre C) (R : C.Obj → Nat → Type) :=
  ∀ {x n}, (X.obj x).obj n → R x n

namespace Test
variable (s : Test C)

def Old (v : (s.dst.obj x).obj n) := ∃ u, (s.inc.val x).app u = v
def read {v : (s.dst.obj x).obj n} (h : s.Old v) := Classical.choose h
theorem image {v : (s.dst.obj x).obj n} (h : s.Old v) :
    (s.inc.val x).app (s.read h) = v := Classical.choose_spec h

theorem source (v : (s.src.obj x).obj n) : s.Old ((s.inc.val x).app v) := ⟨v,rfl⟩

theorem preimage (v : (s.src.obj x).obj n) :
    s.read (s.source v) = v := s.mono _ _ (s.image _)

end Test

theorem apply_eq {f g : Transform X Y} (e : f = g) (a : (X.obj x).obj n) :
    (f.val x).app a = (g.val x).app a := by cases e; rfl

end
end SmallObject
end WeakUnits.Theta
