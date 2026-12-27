module
public import WeakUnits.RelabelPresentations
public import WeakUnits.WalkNerveIso
public import WeakUnits.PureWordComparison

@[expose] public section

/-! # Connected presentations for free terms in each of the three degrees -/

namespace WeakUnits.Cells.Native.FreeSource
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagram Plane.PathCode
open Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}

theorem contracts₁ (E : (objects O).Ends → Type) (p : Alphabet.Word (one E))
    (h : ¬ (letters₁ E).generated p) :
    Nonempty (Bar.Contracts (PureSite.Term.presentations p)) := by
  apply (PureSite.Term.contracts_iff (walkIso E) p).mpr
  apply Pure.terminal
  intro w
  obtain ⟨i,e⟩ := (Pure.generator_iff _ _).mp w
  apply h
  refine ⟨i,((walkIso E).left _).symm.trans ?_⟩
  exact (congrArg (walkIso E).inv.app ((Plane.PathCode.generator i).trans e.symm)).trans
    ((walkIso E).left _)

/-- Connectivity in all three degrees on the same free nonunital
nerves, with an actual nerve contraction in degree one. -/
theorem lemma_9_1 :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p →
      (∃ i, Obstruction.Connected (PureSite.Term.presentations p).Hom i) ∧
      Nonempty (Bar.Contracts (PureSite.Term.presentations p))) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p →
      ∃ i, Obstruction.Connected (PureSite.Term.presentations p).Hom i) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p →
      ∃ i, Obstruction.Connected (PureSite.Term.presentations p).Hom i) :=
  ⟨fun E p h => ⟨(letters₁ E).components p h,contracts₁ E p h⟩,
    fun G p => connected₂ G p,fun G p => connected₃ G p⟩

end
end WeakUnits.Cells.Native.FreeSource
