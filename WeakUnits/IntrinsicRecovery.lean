module
public import WeakUnits.IntrinsicFour

@[expose] public section

/-! # Recovering the realization tests from cell data -/
namespace WeakUnits.Cells.Native.FourNerve
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Labels Labels.Arrays
variable {U : Four.{0}}
noncomputable section

namespace Intrinsic
variable (b : Intrinsic U)
include b

theorem rel₃ : Related (n := 0) (N := last U) (h := by decide) (D₃ U) = U.rel3 :=
  adjacent_last (L := U.four) (h := by decide) (D₃ U) b.innermost.correct

theorem mark₂ : UnitMarking (n := 1) (N := third U) (h := by decide) (D₂ U) :=
  point_marks (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) b.rel₃ (marks₂ U)

theorem next :
    LayerTest (n := 1) (N := third U) (h := by decide) (D₂ U) b.innermost.products :=
  ((AtOne.cellwise (F := D₂ U) (h := by decide) b.innermost (high_marks b.pairs₃)).mpr
    b.thirdTest).layer b.innermost.products b.mark₂

theorem pairs₂ : ProductMarks (D₂ U) :=
  up_products b.mark₂ b.pairs₃ ((point_pairs (n := 0) (L := U.three) (K := last U)
    (j' := by decide) (h := by decide) (F := D₂ U) b.rel₃).mpr b.inThree)

theorem rel₂ : Related (n := 1) (N := third U) (h := by decide) (D₂ U) = U.rel2 :=
  Binary.two_related (V := D₂ U) b.innermost b.next

theorem mark₁ : UnitMarking (n := 2) (N := second U) (h := by decide) (D₁ U) :=
  point_marks (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) b.rel₂ (marks₁ U)

theorem outer :
    LayerTest (n := 2) (N := second U) (h := by decide) (D₁ U) b.next.products :=
  ((AtTwo.cellwise (F := D₁ U) (h := by decide) b.innermost b.next (high_marks b.pairs₂)).mpr
    b.secondTest).layer b.next.products b.mark₁

theorem pairs₁ : ProductMarks (D₁ U) :=
  up_products b.mark₁ b.pairs₂ ((point_pairs (n := 1) (L := U.two) (K := third U)
    (j' := by decide) (h := by decide) (F := D₁ U) b.rel₂).mpr b.inTwo)

theorem recursive : Recursive U :=
  ⟨b.innermost.admits,b.next.admits,b.outer.admits,
    (AtThree.cellwise (F := D₀ U) (h := by decide) b.innermost b.next b.outer
      (high_marks b.pairs₁)).mpr b.firstTest⟩

end Intrinsic

theorem intrinsic_iff (U : Four.{0}) : Intrinsic U ↔ Recursive U :=
  ⟨Intrinsic.recursive,Recursive.intrinsic⟩

theorem intrinsic_comparisons (U : Four.{0}) : Intrinsic U ↔ Coherent U ∧ HomComparison U :=
  (intrinsic_iff U).trans (recursive_iff U)

end
end WeakUnits.Cells.Native.FourNerve
