module
public import Geometry.SolutionBoxes

@[expose] public section

/-! # Recognition of the second functorial weak factorization system -/
namespace WeakUnits.Geometry.Recognition
open CategoryTheory Limits Opposite MorphismProperty
noncomputable section
variable {C : Type 1} [Category.{0} C] {A B X Y : C}

variable {W : MorphismProperty C}

namespace Tests
variable [IsLocallyPresentable.{0} C]
    [IsWeakFactorizationSystem (monomorphisms C) (monomorphisms C).rlp]
    [(monomorphisms C).IsStableUnderCobaseChange] [W.HasTwoOutOfThreeProperty]
    (R : Tests W) (t : (monomorphisms C).rlp ≤ W)
    (k : (monomorphisms C ⊓ W).rlp.llp ≤ monomorphisms C ⊓ W)
include k t in
theorem generated : R.derived.rlp.llp = monomorphisms C ⊓ W := by
  have h : R.derived.rlp.llp ≤ monomorphisms C ⊓ W :=
    (antitone_llp (antitone_rlp (R.below t))).trans k
  have : IsWeakFactorizationSystem R.derived.rlp.llp R.derived.rlp :=
    wfs (fun j : Σ i, R.sols i => (R.box j.1 j.2).test)
  refine le_antisymm h ?_
  intro A B f e
  let d := factorizationData R.derived.rlp.llp R.derived.rlp f
  have m := h _ d.hi
  have p : W d.p := W.of_precomp d.i d.p m.2 (by rw [d.fac]; exact e.2)
  have := hasLiftingProperty_of_wfs (W₁ := monomorphisms C) (W₂ := (monomorphisms C).rlp)
    f d.p e.1 (R.detects _ ⟨d.hp,p⟩)
  exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

include R k t in
theorem second :
    IsWeakFactorizationSystem (monomorphisms C ⊓ W) (monomorphisms C ⊓ W).rlp := by
  rw [← R.generated t k,rlp_llp_rlp]
  exact wfs (fun j : Σ i, R.sols i => (R.box j.1 j.2).test)

include R k t in
theorem second_functorial :
    HasFunctorialFactorization (monomorphisms C ⊓ W) (monomorphisms C ⊓ W).rlp := by
  rw [← R.generated t k,rlp_llp_rlp]
  exact factorizations (fun j : Σ i, R.sols i => (R.box j.1 j.2).test)

include R k t in
theorem trivial :
    (monomorphisms C ⊓ W).rlp ⊓ W = (monomorphisms C).rlp := by
  rw [← R.generated t k,rlp_llp_rlp]
  exact R.complete t

end Tests
end
end WeakUnits.Geometry.Recognition
