module
public import WeakUnits.SelectorPairings
public import WeakUnits.DefinitionSeven

@[expose] public section

variable {width : Nat}

/-! # The selector criterion for the actual two strict composites, with either quantifier -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Tower.Tensor

open Tower.Tensor (Binary Functorial functorial_iff)

/-- The two displayed composites in Proposition 14.2. -/
def strictTranslations (h : d < width) (t : Choice e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
  (∀ y, ((leftPair (h := h) t y).seq (comp h U x x y)).DK) ∧
  ∀ y, ((rightPair (h := h) t y).seq (comp h U y x x)).DK

theorem strict_test (r : Functorial U) (D : Binary h U a) (t : Choice e U q) :
    WeakUnit D q ↔ strictTranslations h t := by
  have k := (functorial_iff U).mp r
  have c := (diagram_iff k).mp D.toDiagram
  refine (unit_test k c D q).trans ((test_choice c k t).trans ?_)
  refine and_congr Iff.rfl (and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_))
  · rw [left_factor]
    exact (left_translation h t y).symm.trans (Strict.dk_cells k _).symm
  rw [right_factor]
  exact (right_translation h t y).symm.trans (Strict.dk_cells k _).symm

/-- Only the inner conditions are used. Neither existence of a weak unit
at x nor the choice of an outer weak unit is an input. -/
theorem proposition_14_2_functors [UpToFour width] (r : Functorial U) (D : Binary h U a)
    (q : Cells.Hom U.layer x x) (e : d+1+n ≤ width) :
    (WeakUnit D q ↔ ∃ t : Choice e U q, strictTranslations h t) ∧
    (WeakUnit D q ↔ ∀ t : Choice e U q, strictTranslations h t) := by
  obtain ⟨t⟩ := lemma_14_1_cells e (inner_bound e) ((functorial_iff U).mp r) q
  exact ⟨⟨fun v => ⟨t,(strict_test r D t).mp v⟩,
    fun ⟨s,u⟩ => (strict_test r D s).mpr u⟩,
    ⟨fun v s => (strict_test r D s).mp v,fun u => (strict_test r D t).mpr (u t)⟩⟩

theorem criterion_maps [UpToFour width] (r : Functorial U)
    (k : ∀ x y z : A.X a, Tower.Tensor.Preserves (comp h U x y z))
    (q : Cells.Hom U.layer x x) (e : d+1+n ≤ width) :
    (∃ t : Choice e U q, strictTranslations h t) ↔
      ∀ t : Choice e U q, strictTranslations h t :=
  let v := proposition_14_2_functors r ((composition_iff r).mpr k) q e
  v.1.symm.trans v.2

end
end WeakUnits.Cells.Native.J
