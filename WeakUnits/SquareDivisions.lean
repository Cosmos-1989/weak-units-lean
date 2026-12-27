module
public import WeakUnits.ShortRefinements
public import WeakUnits.SquareHeight

@[expose] public section

/-! # The eight vertices and eight arrows in the full division category -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Panel Short

abbrev L (k : Bool) : Vertex := binary (left k)
abbrev R (i : Bool) : Vertex := binary (right i)
abbrev T (i k : Bool) : Vertex :=
  ternary (upper_product i k) (lower_product i k) (right i)

abbrev category := Division.category word

def fromL (i k : Bool) : category.Hom (L k) (T i k) :=
  ⟨merge_last (upper_product i k) (lower_product i k) (right i) (left k)⟩

def fromR (i k : Bool) : category.Hom (R i) (T i k) :=
  ⟨merge_first (upper_product i k) (lower_product i k) (right i)⟩

theorem left_area (k) : initialArea (L k) = if k then 3 else 2 := by
  rw [binary_initial]
  cases k <;> rfl

theorem right_area (i) : initialArea (R i) = if i then 7 else 6 := by
  rw [binary_initial]
  cases i <;> rfl

theorem first_area (i k) : initialArea (T i k) = if k then 3 else 2 := by
  rw [ternary_initial]
  cases k <;> rfl

theorem last_area (i k) : finalArea (T i k) = if i then 2 else 3 := by
  rw [ternary_final]
  cases i <;> rfl

/-- The two binary families and the four ternary presentations are distinct
even if the full category contains other objects. -/
def vertex : (Bool ⊕ Bool) ⊕ (Bool × Bool) → Vertex
  | .inl (.inl k) => L k
  | .inl (.inr i) => R i
  | .inr (i,k) => T i k

theorem distinct : Function.Injective vertex := by
  intro a b h
  have n := congrArg (fun d : Vertex => d.shape.outer.len) h
  have s := congrArg initialArea h
  have t := congrArg finalArea h
  rcases a with (k|i)|⟨i,k⟩ <;> rcases b with (l|j)|⟨j,l⟩
  all_goals first | exact (absurd n (by decide : (2 : Nat) ≠ 3))
                  | exact (absurd n (by decide : (3 : Nat) ≠ 2))
                  | skip
  all_goals simp only [vertex,left_area,right_area,first_area,last_area] at s t
  all_goals repeat' first | split at s | split at t
  all_goals simp_all

end
end WeakUnits.Cells.Plane.SquareExample
