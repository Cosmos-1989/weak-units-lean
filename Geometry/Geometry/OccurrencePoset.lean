module
public import WeakUnits.FreeOccurrenceMaps
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Sum.Order

@[expose] public section

/-! # Finite partially ordered sets of occurrences in both dimensions -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}

/-- The occurrence order is independent of any enumeration of the events. -/
structure Events (K : Book M) (a : C) where
  name : K.E a

variable (K a)

def names : Events K a ≃ K.E a where
  toFun := Events.name
  invFun := Events.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : PartialOrder (Events K a) where
  le x y := x = y ∨ K.R a x.name y.name
  lt x y := K.R a x.name y.name
  le_refl _ := .inl rfl
  le_trans := by
    rintro x y z (rfl|h) l
    · exact l
    rcases l with rfl|k
    · exact .inr h
    exact .inr ((K.D a).trans _ _ _ h k)
  le_antisymm := by
    rintro x y (rfl|h) (k|k)
    · rfl
    · rfl
    · exact k.symm
    exact False.elim ((K.D a).irr _ ((K.D a).trans _ _ _ h k))
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · refine fun h => ⟨.inr h,?_⟩
      rintro (rfl|k)
      · exact (K.D a).irr _ h
      exact (K.D a).irr _ ((K.D a).trans _ _ _ h k)
    rintro ⟨rfl|h,g⟩
    · exact False.elim (g (.inl rfl))
    exact h

def numbered : Fin (K.top.count a) ≃ Events K a := by
  let v := (K.D a).base
  have h : v.length = K.top.count a := Cutting.size K.top (K.D a)
  have z : Function.Bijective v.get :=
    ⟨List.nodup_iff_injective_get.mp (K.D a).nodup,fun x => List.get_of_mem ((K.D a).all x)⟩
  exact ((finCongr h.symm).trans (Equiv.ofBijective _ z)).trans (names K a).symm

instance : Fintype (Events K a) := Fintype.ofEquiv _ (numbered K a)

theorem card : Fintype.card (Events K a) = K.top.count a :=
  (Fintype.card_congr (numbered K a).symm).trans (Fintype.card_fin _)

theorem empty_iff : IsEmpty (Events K a) ↔ K.top.count a = 0 := by
  rw [← card,Fintype.card_eq_zero_iff]

theorem event_lt (x y : Events K a) : x < y ↔ K.R a x.name y.name := Iff.rfl

end
end WeakUnits.Geometry.Occurrence
