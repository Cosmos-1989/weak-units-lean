module
public import WeakUnits.IntrinsicSquareClasses

@[expose] public section

/-! # Exact recovery in the free strict three-category for any initial history -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Syntax Words
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {p q : List (TopCells 3 P.T)}
    {l : Steps3 P.syntax₃}

theorem history_class (h : P.Runs₃ a l) (k : Steps3 P.syntax₃) :
    P.Runs₃ a k ↔ orbit l k := by
  rw [P.runs_volume,reading_iff]
  exact Iff.of_eq (congrFun (presents_as_orbit (P.presents_history h)) k)

theorem empty_word (h : P.Runs₃ a l) : Identity P.T a ↔ l = [] := by
  have e : (P.top a).val.count = l.length :=
    (top3 P.syntax₃).length (P.presents_history h)
  exact (P.old_identity a).symm.trans ((P.old_count a).trans
    (Iff.trans (Iff.of_eq (congrArg (· = 0) e)) List.length_eq_zero_iff))

theorem decode (h : P.Runs₃ a l) (s : List (Steps3 P.syntax₃ → Prop)) :
    decomposes l s ↔ ∃ p, StringOf P.T p a ∧ P.factorClasses p = s ∧
      ∀ q, StringOf P.T q a → P.factorClasses q = s → q = p := by
  constructor
  · intro t
    obtain ⟨k,e,g,_⟩ := (factors_unique (P.presents_history h)).mp t
    obtain ⟨u,rfl,r⟩ := lift_product (C := P.C) e (P.top a).property
    have w : StringOf P.T (u.map P.pack₃) a :=
      P.strict_strings.mpr ((P.factors_iff _).mpr ⟨u,r,rfl⟩)
    have z : P.factorClasses (u.map P.pack₃) = s := by
      unfold factorClasses
      rw [P.underlying_terms,g]
    exact ⟨_,w,z,fun q v x => P.classes_injective v w (x.trans z.symm)⟩
  rintro ⟨p,t,rfl,_⟩
  exact read_product (P.presents_history h) (P.underlying_product t)

theorem refine_classes (h : P.Runs₃ a l) (u : StringOf P.T p a) (v : StringOf P.T q a) :
    refines l (P.factorClasses p) (P.factorClasses q) ↔
      Finer (model3 P.syntax₃) (P.top a).val (P.underlyingTerms p) (P.underlyingTerms q) :=
  actual_refinement (P.presents_history h) (P.underlying_product u) (P.underlying_product v)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
