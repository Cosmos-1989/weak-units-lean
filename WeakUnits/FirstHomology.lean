module
public import WeakUnits.IntegralChains

@[expose] public section

/-! # First integral homology of a simplicial set via the unnormalized complex -/

namespace WeakUnits.Pasting.Integral
open Theta.Strings (endpoints triangle arrow_ext)
open Cylinder (const)
variable {X Y Z : Simp} {A B : Type}

open Integral.Sum

structure Cycle (X : Simp) where
  chain : Sum (X.obj 1)
  closed : ∀ g, eval (d₀ X g) chain = 0

/-- The difference is the alternating boundary of a finite integral
sum of triangles. Testing against all functions includes all one-edge
coefficient tests. -/
def Related (a b : Cycle X) : Prop :=
  ∃ t : Sum (X.obj 2), ∀ f, eval f a.chain - eval f b.chain = eval (d₁ X f) t

theorem rel_refl (a : Cycle X) : Related a a :=
  ⟨.zero,fun _ => Int.sub_self _⟩

theorem rel_symm {a b : Cycle X} (h : Related a b) : Related b a := by
  obtain ⟨t,h⟩ := h
  exact ⟨.neg t,fun f => by rw [eval,← h]; omega⟩

theorem rel_trans {a b c : Cycle X} (h : Related a b) (k : Related b c) : Related a c := by
  obtain ⟨t,h⟩ := h
  obtain ⟨s,k⟩ := k
  exact ⟨.add t s,fun f => by rw [eval,← h,← k]; omega⟩

def homologous (X : Simp) : Setoid (Cycle X) where
  r := Related
  iseqv := ⟨rel_refl,rel_symm,rel_trans⟩

def H₁ (X : Simp) := Quotient (homologous X)

def cls (a : Cycle X) : H₁ X := Quotient.mk _ a

theorem equal {a b : Cycle X} : cls a = cls b ↔ Related a b :=
  ⟨fun e => Quotient.exact e,fun h => Quotient.sound (s := homologous X) h⟩

def empty (X : Simp) : Cycle X := ⟨.zero,fun _ => rfl⟩

instance : Zero (H₁ X) := ⟨cls (empty X)⟩

structure Cocycle (X : Simp) where
  value : X.obj 1 → Int
  closed : ∀ t, d₁ X value t = 0

namespace Cocycle

def pair (f : Cocycle X) : H₁ X → Int :=
  Quotient.lift (fun a => eval f.value a.chain) (by
    rintro a b ⟨t,h⟩
    have e := h f.value
    rw [funext f.closed,eval_zero] at e
    exact Int.sub_eq_zero.mp e)

theorem zero (f : Cocycle X) : f.pair 0 = 0 := rfl

theorem of_class (f : Cocycle X) (a : Cycle X) :
    f.pair (cls a) = eval f.value a.chain := rfl

theorem detects (f : Cocycle X) {u : H₁ X} (e : f.pair u ≠ 0) : u ≠ 0 :=
  fun h => e ((congrArg f.pair h).trans f.zero)

theorem exact_zero (f : Cocycle X) (g : X.obj 0 → Int) (e : f.value = d₀ X g)
    (a : Cycle X) : f.pair (cls a) = 0 := by
  rw [of_class,e,a.closed]

end Cocycle

end WeakUnits.Pasting.Integral
