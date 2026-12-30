module
public import Geometry.StrictFactorOrder
public import WeakUnits.IntrinsicTopStrings

@[expose] public section

/-! # Ideal chains and nonidentity strings defined in the strict three-category -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)

/-- Only the underlying category and the cell enter this type. -/
abbrev InternalStrings (T : (strict 3).Obj) (v : Globes.TopCells 3 T) :=
  {l // Globes.StringOf T l v}

def intrinsicFactors : InternalStrings P.T a ≃ Factors P a where
  toFun u := ⟨u.val,P.strict_strings.mp u.property⟩
  invFun f := ⟨f.terms,P.strict_strings.mpr f.valid⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem no_events : IsEmpty (Occ P a) ↔ Globes.Identity P.T a :=
  (idle P a).trans (P.old_identity a)

theorem full_iff : (description 3).HasDimension (P.volume a) 3 ↔ ¬ Globes.Identity P.T a :=
  (P.height_three a).trans (not_congr (P.old_identity a))

theorem length_bound (s : InternalStrings P.T a) :
    s.val.length ≤ Fintype.card (Occ P a) := by
  unfold Occ
  rw [Occurrence.card]
  exact P.string_bound s.property

theorem exists_string : Nonempty (InternalStrings P.T a) ↔ ¬ Globes.Identity P.T a := by
  refine ⟨?_,fun h => ⟨⟨[a],.one h⟩⟩⟩
  rintro ⟨s⟩ h
  have : IsEmpty (Occ P a) := (no_events P a).mpr h
  have l := length_bound P a s
  rw [Fintype.card_eq_zero] at l
  exact s.property.nonempty (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l))

variable (h : ¬ Globes.Identity P.T a)

def idealChains : InternalStrings P.T a ≃ ChainsAt (P.top a) :=
  (intrinsicFactors P a).trans (theorem_3_2 P a (mt (P.old_identity _).mp h)).toEquiv

theorem refinement_iff (s t : InternalStrings P.T a) :
    idealChains P a h s ≤ idealChains P a h t ↔
      Finer (Rewriting.model3 P.syntax₃) (P.top a).val
        (s.val.map fun x => (P.top x).val) (t.val.map fun x => (P.top x).val) :=
  (theorem_3_2 P a (mt (P.old_identity _).mp h)).map_rel_iff.trans
    (refinement P a (intrinsicFactors P a s) (intrinsicFactors P a t))

theorem empty_chain (s : InternalStrings P.T a) :
    (idealChains P a h s).flag.val = [] ↔ s.val = [a] :=
  (trivial_iff P a (mt (P.old_identity _).mp h) (intrinsicFactors P a s)).symm

def at_dimension_three (d : (description 3).HasDimension (P.volume a) 3) :
    InternalStrings P.T a ≃ ChainsAt (P.top a) :=
  idealChains P a ((full_iff P a).mp d)

end
end WeakUnits.Geometry.Subdivision.StrictHistories
