module
public import WeakUnits.PaddedComparisonData

@[expose] public section

/-! # A common induction principle for the two measures on labelled words -/

namespace WeakUnits.Cells.Plane
open Native Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address PathCode Ribbon
noncomputable section

namespace Comparison
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}

/-- One and the same padding must give both the nullhomotopy and descent.
There is no bound on the grade of the entire padded word. -/
structure Grading (E : (objects O).Ends → Type) where
  measure : ∀ {G : (paths E).Ends → Type}, Alphabet.Word (two G) → Paths.Rank
  original : ∀ {G : (paths E).Ends → Type} (p : Alphabet.Word (two G))
    {q : Alphabet.Word (two (Tagged G))},
    Term.Factor (pureNerve (two (Tagged G))) q (name (widths E) p) →
      Paths.order (measure q) (measure p)
  padded : ∀ {G : (paths E).Ends → Type} (p : Alphabet.Word (two G)),
    Seamless (readDisk p) → 2 ≤ number (widths E) (readDisk p) →
    ∃ R : Paths.Amount (Tagged G),
      (∃ j, Pasting.Homotopic (Bar.induced (Term.change (Adjoin.pad R).nerve (name (widths E) p)))
        (Bar.induced (Bar.fix (Term.presentations (name (widths E) p)) j))) ∧
      ¬ (letters₂ (Adjoin (Tagged G))).generated ((Adjoin.pad R).word (name (widths E) p)) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q
        ((Adjoin.pad R).word (name (widths E) p)) → Paths.order (measure q) (measure p)

/-- The independent proof using only the initial and terminal runs of a route. -/
def Grading.routes (c : ContractsPadding E) : Grading E where
  measure p := Paths.rank (widths E) (readDisk p)
  original p := Construction.original p
  padded p h t := by
    obtain ⟨M,s,null⟩ := c p h t
    exact ⟨Construction.amounts p M s,null,Construction.genuine p M s t,
      fun _ => Construction.smaller p M s h t⟩

end Comparison

end
end WeakUnits.Cells.Plane
