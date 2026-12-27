module
public import WeakUnits.SectionNine
public import WeakUnits.TheoremEleven
public import WeakUnits.NaturalPathTheorem
public import WeakUnits.RecoverComparisonDiagram

@[expose] public section

/-! # Relative paths and strict spans for the comparisons defined in Section 9 -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
open FourNerve
open Cells.Algebraic (NaturalPaths lemma_12_1)
namespace PureRows

/-- Theorem 11.2 with the hypothesis stated on rectangles. -/
theorem comparison_paths {T : Pre (theta 4)} {R : Pre (siteCat 4)} {A : Fin 2 → Four.{0}}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (b : ∀ j, AtThree.FullLabels (A j) R)
    (c : ∀ j, Comparison u (b j)) : RelativePaths b :=
  theorem_11_2 b u k z (fun j => (section_nine k z u).mp (c j))

variable {J : Category.{0,0}} {R : Target (opposite J) (siteCat 4)}

/-- The hypotheses at the beginning of Section 12 imply both natural
path extension and the strict span. The conclusions include reflection
of weak equivalences by the labels on both sides and in the middle. -/
theorem diagram_comparisons (P : PresentedArrows R) (i : Injective R) (B : Sides R)
    (c : ∀ j a, Comparison (P.present a) ((B.labelled j).mark a)) :
    NaturalPaths B ∧
    (∀ j, InSource (B.side j)) ∧
    (∀ j {a d} (f : (opposite J).Hom a d),
      StrictMap.Weak ((B.side j).res f) ↔ OnPure (R.res f)) ∧
    ∃ s : MarkedSpan B, (∀ j a, Recursive.DK (s.covers j a).unital) ∧
      ∀ {a d} (f : (opposite J).Hom a d),
        StrictMap.Weak (s.action.res f) ↔ OnPure (R.res f) := by
  have h := fun j a => (section_nine (P.complete a) (P.top a) (P.present a)).mp (c j a)
  obtain ⟨w,t⟩ := P.strict_span i B h
  exact ⟨lemma_12_1 B i (fun a => ⟨P.model a,P.complete a,P.top a,⟨P.present a⟩⟩) h,
    w,fun j {_ _} f => P.detects (B.labelled j) (h j) f,t⟩

end PureRows
end
end WeakUnits.Theta.Indexed
