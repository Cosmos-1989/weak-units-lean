module
public import WeakUnits.IntrinsicPrefixFlags

@[expose] public section

/-! # Strict strings correspond to flags in the intrinsic occurrence set -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Computad.Occurrences Rewriting.Syntax Words Cutting
open Rewriting.Marked (Graph precedes)
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l k : Steps3 P.syntax₃}
variable {p q : List (TopCells 3 P.T)} {U V : List (E (P.top a) → Bool)}

open Factorizations

theorem intrinsic_refinement (c : P.intrinsicCuts a p U) (d : P.intrinsicCuts a q V) :
    Finer (model3 P.syntax₃) (P.top a).val (P.underlyingTerms p) (P.underlyingTerms q) ↔
      U.Sublist V :=
  (data (P.top a)).refinement c d

theorem intrinsic_unique (s : StringOf P.T p a) (t : StringOf P.T q a)
    (c : P.intrinsicCuts a p U) (d : P.intrinsicCuts a q V) : p = q ↔ U = V := by
  have k := (data (P.top a)).equal c d
  refine ⟨fun e => k.mp (congrArg P.underlyingTerms e),fun e => ?_⟩
  exact P.classes_injective s t (congrArg classes (k.mpr e))

theorem intrinsic_trivial (s : StringOf P.T p a) (c : P.intrinsicCuts a p U) :
    p = [a] ↔ U = [] := by
  obtain ⟨l,h⟩ := P.history_exists a
  rw [P.trivial_cut h s (P.history_cuts h c)]
  exact ⟨fun e => P.history_injective h (a₁ := U) (a₂ := []) e,by rintro rfl; rfl⟩

theorem intrinsic_chain (e : ¬ Identity P.T a) :
    Chain (R (P.top a)) U ↔
      ∃ p, StringOf P.T p a ∧ P.intrinsicCuts a p U ∧
        ∀ q, StringOf P.T q a → P.intrinsicCuts a q U → q = p := by
  obtain ⟨_,_,h⟩ := P.theorem_3_2 a
  have r := h (mt (P.old_identity a).mp e)
  constructor
  · intro k
    obtain ⟨l,g,_⟩ := (r.chains U).mp k
    have j := (string_iff _ _).mpr ((top3 P.syntax₃).product_iff.mpr
      ((data (P.top a)).matches_factors g))
    have s : StringOf P.T (l.map P.pack₃) a :=
      P.strict_strings.mpr ((P.factors_iff _).mpr ⟨l,j,rfl⟩)
    have c : P.intrinsicCuts a (l.map P.pack₃) U := by
      rw [intrinsicCuts,P.underlying_terms]
      exact g
    exact ⟨_,s,c,fun _ t d => (P.intrinsic_unique t s d c).mpr rfl⟩
  rintro ⟨_,_,c,_⟩
  exact (data (P.top a)).matches_chain c

end
end WeakUnits.StrictTower.Globes.Internal.Computad
