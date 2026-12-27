module
public import Geometry.LiftedEdges
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! # Integer powers of a loop with unit winding -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace IntegralPath
variable {J : Ordinary.Category.{0,0}} {a b c : J.Obj}


variable {Z : Type*} [TopologicalSpace Z] {x : Z} (f : C(Z,Circle)) (g : FundamentalGroup Z x)

theorem shift_pow (h : Shift (g.toPath.map f) 1) (n : ℕ) :
    Shift ((g ^ n).toPath.map f) n := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    exact Shift.refl _
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    change Shift ((g.toPath.trans (g ^ n).toPath).map f) _
    rw [maps_trans,add_comm]
    exact h.trans ih

theorem infinite (h : Shift (g.toPath.map f) 1) :
    Function.Injective fun k : ℤ => g ^ k := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  apply not_isOfFinOrder_of_injective_pow
  intro i j e
  change g ^ i = g ^ j at e
  have h' := shift_pow f g h i
  rw [e] at h'
  exact_mod_cast h'.unique (shift_pow f g h j)

end IntegralPath

end
end WeakUnits.Geometry
