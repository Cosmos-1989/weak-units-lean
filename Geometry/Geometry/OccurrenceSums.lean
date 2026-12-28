module
public import Geometry.OccurrenceHistories

@[expose] public section

/-! # Disjoint sums of event posets along both lower composition axes -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}

open Rewriting Marked

def disjoint {f : K.E a ⊕ K.E b → K.E c} (bij : Function.Bijective f)
    (h : ∀ i j, K.R c (f i) (f j) ↔ sumOrder (K.R a) (K.R b) i j) :
    (Events K a ⊕ Events K b) ≃o Events K c := by
  let e := (Equiv.sumCongr (names K a) (names K b)).trans
    ((Equiv.ofBijective _ bij).trans (names K c).symm)
  apply OrderIso.ofRelIsoLT
  refine ⟨e,?_⟩
  intro i j
  cases i <;> cases j
  · exact (h (.inl _) (.inl _)).trans (@Sum.inl_lt_inl_iff (Events K a) (Events K b) _ _ _ _).symm
  · exact (h (.inl _) (.inr _)).trans (iff_of_false id Sum.not_inl_lt_inr)
  · exact (h (.inr _) (.inl _)).trans (iff_of_false id Sum.not_inr_lt_inl)
  · exact (h (.inr _) (.inr _)).trans (@Sum.inr_lt_inr_iff (Events K a) (Events K b) _ _ _ _).symm

def sum {m : C → C → C} (u : K.Pairing m a b) :
    (Events K a ⊕ Events K b) ≃o Events K (m a b) :=
  disjoint ⟨u.name_injective,u.all⟩ u.order

variable {P : Rules} {Z : Three P} {x y z : Cell3 Z} {d : Axis}

abbrev Occ (x : Cell3 Z) := Events (spaceBook Z) x

def product (e : d.Fits x.src y.src) (u : d.lower x y = z) :
    (Occ x ⊕ Occ y) ≃o Occ z :=
  let h := Register.product_order e u
  disjoint h.bijective h.disjoint

theorem product_left (e : d.Fits x.src y.src) (u : d.lower x y = z) (i : Occ x) :
    (product e u (.inl i)).name =
      Register.indexAt (Register.combined e) z u (.inl i.name) := rfl

theorem product_right (e : d.Fits x.src y.src) (u : d.lower x y = z) (j : Occ y) :
    (product e u (.inr j)).name =
      Register.indexAt (Register.combined e) z u (.inr j.name) := rfl

theorem same_product (e : d.Fits x.src y.src)
    (u : (spaceBook Z).Pairing d.lower x y) :
    product e (z := d.lower x y) rfl = sum u := by
  have h := (Register.product_order e (c := d.lower x y) rfl).changes.coherent
    (Register.normalized e u).changes
  ext i
  apply (names _ _).injective
  cases i with
  | inl j => exact congrFun h (.inl j.name)
  | inr j => exact congrFun h (.inr j.name)

end
end WeakUnits.Geometry.Occurrence
