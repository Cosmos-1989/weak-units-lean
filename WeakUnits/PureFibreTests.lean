module
public import WeakUnits.ParallelPairTests
public import WeakUnits.RealizedCoverage

@[expose] public section

/-! # The recognition tests on all fixed-boundary component sets -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

def objectClass (v : AtThree.FullLabels A Z) (x : A.O) :=
  ((low₀ Z).obj (peak 0)).cls ((lab₀ v).app (x := peak 0) x)

/-- The hypotheses of Lemma 8.1 on an arbitrary pure labelling in
dimension four, stated on the sets of connected components themselves.
The source supplies no choices of representatives in the fibres. -/
structure ComponentComparison (v : AtThree.FullLabels A Z) : Prop where
  objects : Function.Surjective (objectClass v)
  one : ∀ w, Function.Surjective (at₁.componentOf (Presents.lower₁ Z) (lab₁ v) w)
  two : ∀ w, Function.Surjective (at₂.componentOf (Presents.lower₂ Z) (lab₂ v) w)
  three : ∀ w, Function.Surjective (at₃.componentOf (Presents.lower₃ Z) (lab₃ v) w)
  four_injective : ∀ w, Function.Injective (at₄.componentOf Z v w)
  four_surjective : ∀ w, Function.Surjective (at₄.componentOf Z v w)

theorem componentComparison_iff : ComponentComparison v ↔ Tests v := by
  constructor
  · intro k
    exact ⟨fun y => k.objects (((low₀ Z).obj (peak 0)).cls y),
      (at₁.full_iff _ _).mpr k.one,middle_iff.mpr ⟨k.two,k.three⟩,
      (at₄.full_iff _ _).mpr k.four_surjective,(at₄.faithful_iff _ _).mpr k.four_injective⟩
  intro k
  obtain ⟨p,q⟩ := middle_iff.mp k.middle
  refine ⟨?_,(at₁.full_iff _ _).mp k.arrows,p,q,(at₄.faithful_iff _ _).mp k.separates,
    (at₄.full_iff _ _).mp k.top⟩
  intro t
  obtain ⟨y,rfl⟩ := Quotient.exists_rep t
  exact k.objects y

theorem ComponentComparison.coverage (k : ComponentComparison v) : AtThree.Coverage v :=
  middle_iff.mpr ⟨k.two,k.three⟩

/-- Every fibrant presentation of the realization has these tests on
its canonical label, simultaneously at all prescribed boundaries. -/
theorem canonical_comparison (r : FourNerve.Recursive A) (u : Presents (FourNerve.real A) Z) :
    ComponentComparison (canonicalLabel u) :=
  componentComparison_iff.mpr (classifies r u)

end
end WeakUnits.Theta.Indexed
