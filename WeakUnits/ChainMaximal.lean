module
public import WeakUnits.LargeHomotopyLift

@[expose] public section

/-! # A maximal partial solution from compatible unions of chains -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z


namespace Chains
variable {P : Type u}

def Chain (R : P → P → Prop) (S : P → Prop) :=
  ∀ {x y}, S x → S y → R x y ∨ R y x

structure Order (P : Type u) where
  le : P → P → Prop
  reflexive : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x = y
  join : ∀ S, Chain le S → P
  ub : ∀ {S} (c : Chain le S) {x}, S x → le x (join S c)
  least : ∀ {S} (c : Chain le S) {x}, (∀ {y}, S y → le y x) → le (join S c) x

namespace Order
variable (o : Order P) (f : P → P)

inductive Built : P → Prop where
  | next {x : P} (h : Built x) : Built (f x)
  | sup (S : P → Prop) (c : Chain o.le S) (h : ∀ {x}, S x → Built x) : Built (o.join S c)

def Closed (x : P) := ∀ {y}, o.Built f y → o.le y x → ¬o.le x y → o.le (f y) x

variable (step : ∀ x, o.le x (f x))
include step

theorem split {x : P} (h : o.Closed f x) {y : P} (a : o.Built f y) :
    o.le y x ∨ o.le (f x) y := by
  induction a with
  | @next y t ih =>
    rcases ih with e|e
    · by_cases j : o.le x y
      · obtain rfl := o.anti e j
        exact .inr (o.reflexive _)
      exact .inl (h t e j)
    exact .inr (o.trans e (step y))
  | sup S c _ ih =>
    by_cases b : ∃ y, S y ∧ o.le (f x) y
    · obtain ⟨y,v,w⟩ := b
      exact .inr (o.trans w (o.ub c v))
    exact .inl (o.least c fun {y} v => (ih v).resolve_right fun w => b ⟨y,v,w⟩)

theorem closed {x : P} (a : o.Built f x) : o.Closed f x := by
  induction a with
  | @next x _ ih =>
    intro y b _ j
    have h := (o.split f step ih b).resolve_right j
    by_cases t : o.le x y
    · obtain rfl := o.anti h t
      exact o.reflexive _
    exact o.trans (ih b h t) (step x)
  | sup S c _ ih =>
    intro y b _ j
    have a : ∃ x, S x ∧ ¬ o.le x y := by
      apply Classical.byContradiction
      intro g
      exact j (o.least c fun {x} h => Classical.byContradiction fun u => g ⟨x,h,u⟩)
    obtain ⟨x,v,w⟩ := a
    have low := (o.split f step (ih v) b).resolve_right fun z => w (o.trans (step x) z)
    exact o.trans (ih v b low w) (o.ub c v)

theorem fixed : ∃ x, o.le (f x) x := by
  have c : Chain o.le (o.Built f) :=
    fun {x y} a b => (o.split f step (o.closed f step b) a).imp_right (o.trans (step y))
  exact ⟨_,o.ub c (.next (.sup _ c (fun h => h)))⟩

omit step in
theorem maximal : ∃ x, ∀ y, o.le x y → o.le y x := by
  have next (x : P) : ∃ y, o.le x y ∧ (o.le y x → ∀ z, o.le x z → o.le z x) := by
    by_cases h : ∃ y, o.le x y ∧ ¬o.le y x
    · obtain ⟨y,k,l⟩ := h
      exact ⟨y,k,fun r => (l r).elim⟩
    exact ⟨x,o.reflexive _,fun _ z e => Classical.byContradiction (fun k => h ⟨z,e,k⟩)⟩
  obtain ⟨x,h⟩ := o.fixed (fun x => (next x).choose) (fun x => (next x).choose_spec.1)
  exact ⟨x,(next x).choose_spec.2 h⟩

end Order

end Chains

end
end WeakUnits.Rezk.Kan
