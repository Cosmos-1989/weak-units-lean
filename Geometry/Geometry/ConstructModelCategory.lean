module
public import Geometry.GeneratedLocalMaps

@[expose] public section

/-! # The model structure recognized by a small family of weak squares -/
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
open HomotopicalAlgebra

/-- The construction is local to the choice of weak equivalences. Several
localizations can be defined on the very same underlying category. -/
@[instance_reducible] def model (R : Tests W) (t : (monomorphisms C).rlp ≤ W)
    (k : (monomorphisms C ⊓ W).rlp.llp ≤ monomorphisms C ⊓ W) [HasFiniteLimits C] :
    ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨monomorphisms C⟩
  letI : CategoryWithFibrations C := ⟨(monomorphisms C ⊓ W).rlp⟩
  letI : CategoryWithWeakEquivalences C := ⟨W⟩
  have : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs W.HasTwoOutOfThreeProperty
  have : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem (monomorphisms C) ((monomorphisms C ⊓ W).rlp ⊓ W)
    rw [R.trivial t k]
    infer_instance
  have : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := R.second t k
  exact ModelCategory.mk' C

end Tests
end
end WeakUnits.Geometry.Recognition
