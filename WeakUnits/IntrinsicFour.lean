module
public import WeakUnits.IntrinsicOuter
public import WeakUnits.RecursiveSource

@[expose] public section

/-! # An intrinsic definition of the recursive source in dimension four -/
namespace WeakUnits.Cells.Native.FourNerve
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Labels Labels.Arrays
variable {U : Four.{0}}
noncomputable section

/-- All four predicates involve only compositions, relations on parallel
cells and the free resolutions of a point. The selectors occur under
existential quantifiers and are never extra structure on an object. -/
structure Intrinsic (U : Four.{0}) : Prop where
  inFour : CompatibleUnits U.four 3 rfl U.equal4
  inThree : CompatibleUnits U.three 2 rfl U.rel3
  inTwo : CompatibleUnits U.two 1 rfl U.rel2
  top : HasUnits U.four 3 rfl U.equal4
  thirdTest : AtOne.Test (by decide) (by decide) U.four
  secondTest : AtTwo.Test (by decide) (by decide) (by decide) U.four
  firstTest : AtThree.Test (by decide) (by decide) (by decide) (by decide) U.four

theorem Recursive.intrinsic (r : Recursive U) : Intrinsic U := by
  have q := r.quasi
  exact ⟨r.coherent.inFour,r.coherent.inThree,r.coherent.inTwo,r.coherent.has.2.2.2,
    (AtOne.cellwise (F := D₂ U) q.level₃ r.row₂.closed).mp r.row₂,
    (AtTwo.cellwise (F := D₁ U) q.level₃ q.level₂ r.row₁.closed).mp r.row₁,
    (AtThree.cellwise (F := D₀ U) q.level₃ q.level₂ q.level₁ r.row₀.closed).mp r.row₀⟩

namespace Intrinsic
variable (b : Intrinsic U)
include b

theorem innermost :
    LayerTest (n := 0) (N := last U) (h := by decide) (D₃ U) (basis (D₄ U)) :=
  ((AtZero.cellwise (L := U.four) (h := by decide) (F := D₃ U)).mpr b.top).layer
    (basis (D₄ U)) (HomComparison.mark₃ U)

theorem pairs₃ : ProductMarks (D₃ U) :=
  up_products (HomComparison.mark₃ U) (empty_products (D₄ U)) ((HomComparison.pair₃ U).mpr b.inFour)

end Intrinsic

end
end WeakUnits.Cells.Native.FourNerve
