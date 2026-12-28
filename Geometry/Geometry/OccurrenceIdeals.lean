module
public import Geometry.OccurrencePoset
public import Mathlib.Order.UpperLower.CompleteLattice

@[expose] public section

/-! # Two-factor decompositions are precisely the lower sets of the event order -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}
open Orders Factorizations

/-- Reflexive cuts allow the two stationary factorizations. -/
abbrev Closed (K : Book M) (a : C) := LowerSet (Events K a)

def select (u : Closed K a) (i : K.E a) : Bool := by
  classical
  exact decide (Events.mk i ∈ u)

theorem select_iff (u : Closed K a) (i : K.E a) :
    select u i = true ↔ Events.mk i ∈ u := by
  classical
  exact decide_eq_true_iff

theorem select_ideal (u : Closed K a) : Ideal (K.R a) (select u) := by
  intro i j h t
  exact (select_iff u i).mpr (u.lower (.inr h) ((select_iff u j).mp t))

theorem select_le (u v : Closed K a) : Included (select u) (select v) ↔ u ≤ v := by
  refine ⟨fun h => LowerSet.coe_subset_coe.mp ?_,fun h i t =>
    (select_iff v i).mpr (LowerSet.coe_subset_coe.mpr h ((select_iff u i).mp t))⟩
  rintro ⟨i⟩ hi
  exact (select_iff v i).mp (h _ ((select_iff u i).mpr hi))

theorem select_injective : Function.Injective (select (K := K) (a := a)) := by
  intro u v h
  apply le_antisymm
  · rw [← select_le,h]; exact fun _ => id
  · rw [← select_le,h]; exact fun _ => id

theorem select_lt (u v : Closed K a) : StrictSub (select u) (select v) ↔ u < v := by
  rw [StrictSub,select_le,lt_iff_le_and_ne,Ne,select_injective.eq_iff]

def lower {f : K.E a → Bool} (h : Ideal (K.R a) f) : Closed K a where
  carrier := {x | f x.name = true}
  lower' := by
    intro i j t
    rcases t with rfl|t
    · exact id
    exact h _ _ t

theorem select_lower {f : K.E a → Bool} (h : Ideal (K.R a) f) : select (lower h) = f := by
  funext i
  exact Bool.eq_iff_iff.mpr (select_iff _ _)

def cut (K : Book M) (a : C) : K.Pair a ≃ Closed K a where
  toFun v := lower v.ideal
  invFun u := (K.realizes (select_ideal u)).choose
  left_inv v := Book.Pair.inj ((K.realizes (select_ideal (lower v.ideal))).choose_spec.trans
    (select_lower v.ideal))
  right_inv u := select_injective ((select_lower _).trans (K.realizes (select_ideal u)).choose_spec)

theorem cut_iff (v : K.Pair a) (x : Events K a) :
    x ∈ cut K a v ↔ v.mark x.name = true := Iff.rfl

end
end WeakUnits.Geometry.Occurrence
