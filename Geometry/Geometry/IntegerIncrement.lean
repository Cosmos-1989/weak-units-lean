module
public import Geometry.SimplexCoverLifting

@[expose] public section

/-! # Integer increments of a lifted simplex are independent of the lift -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
variable {X Y : Pasting.Simp} {m n : ℕ}

theorem turn_exists (x : ℝ) : ∃ k : ℤ, (k : ℝ) = x - represent (x : Circle) := by
  have e : ((x - represent (x : Circle) : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub,rep,sub_self]
  obtain ⟨k,h⟩ := (AddCircle.coe_eq_zero_iff _).mp e
  exact ⟨k,by simpa using h⟩

def turn (x : ℝ) := (turn_exists x).choose

theorem cast_turn (x : ℝ) : (turn x : ℝ) = x - represent (x : Circle) :=
  (turn_exists x).choose_spec

def increment (u : C(Point n,ℝ)) (a b : Point n) : ℤ := turn (u b) - turn (u a)

theorem integral_increment (u : C(Point n,ℝ)) (a b : Point n) {p q : ℤ}
    (s : u a = p) (t : u b = q) : increment u a b = q - p := by
  apply Int.cast_injective (α := ℝ)
  rw [increment,Int.cast_sub,cast_turn,cast_turn,s,t,integer_zero,integer_zero,
    Int.cast_sub,sub_sub_sub_cancel_right]

theorem same_lift_difference {u v : C(Point n,ℝ)}
    (e : ∀ z, (u z : Circle) = (v z : Circle)) (a b : Point n) :
    u b - v b = u a - v a := by
  let d := fun z => u z - v z
  have p (z : Point n) : (d z : Circle) = 0 := by
    dsimp only [d]
    rw [AddCircle.coe_sub,e,sub_self]
  exact congrFun (cover.eq_of_comp_eq (g₁ := d) (g₂ := fun _ => d a)
    (u.continuous.sub v.continuous) continuous_const (funext fun x => (p x).trans (p a).symm)
    a rfl) b

theorem increment_eq {u v : C(Point n,ℝ)}
    (e : ∀ z, (u z : Circle) = (v z : Circle)) (a b : Point n) :
    increment u a b = increment v a b := by
  have d (x : Point n) : (turn (u x) : ℝ) - turn (v x) = u x - v x := by
    rw [cast_turn,cast_turn,e,sub_sub_sub_cancel_right]
  apply Int.cast_injective (α := ℝ)
  rw [increment,increment,Int.cast_sub,Int.cast_sub,← sub_eq_zero,sub_sub_sub_comm,
    d,d,same_lift_difference e a b,sub_self]

end
end WeakUnits.Geometry.IntegralPath
