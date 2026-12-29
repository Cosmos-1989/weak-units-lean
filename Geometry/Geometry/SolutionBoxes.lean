module
public import Geometry.WeakSquares

@[expose] public section

/-! # A set of weak monomorphisms detecting trivial fibrations -/
namespace WeakUnits.Geometry.Recognition
open CategoryTheory Limits Opposite MorphismProperty
noncomputable section
variable {C : Type 1} [Category.{0} C] {A B X Y : C}

variable {W : MorphismProperty C}

structure Tests (W : MorphismProperty C) where
  index : Type
  source : index → C
  target : index → C
  gen : ∀ i, source i ⟶ target i
  mono : ∀ i, Mono (gen i)
  generates : (ofHoms gen).rlp = (monomorphisms C).rlp
  sols : index → Type
  box : ∀ i, sols i → Box W (gen i)
  covers : ∀ i {X Y : C} (a : source i ⟶ X) (f : X ⟶ Y) (b : target i ⟶ Y),
    W f → a ≫ f = gen i ≫ b → ∃ j, (box i j).Through a f b

namespace Tests
variable [HasPushouts C] [HasFactorization (monomorphisms C) (monomorphisms C).rlp]
  (R : Tests W)

def derived : MorphismProperty C :=
  ofHoms (fun j : Σ i, R.sols i => (R.box j.1 j.2).test)

theorem below [(monomorphisms C).IsStableUnderCobaseChange] [W.HasTwoOutOfThreeProperty]
    (t : (monomorphisms C).rlp ≤ W) : R.derived ≤ monomorphisms C ⊓ W := by
  rintro _ _ _ ⟨j⟩
  exact ⟨(R.box j.1 j.2).mono_test (R.mono _),(R.box j.1 j.2).weak_test t⟩

theorem detects : R.derived.rlp ⊓ W ≤ (monomorphisms C).rlp := by
  rw [← R.generates]
  rintro X Y f ⟨h,k⟩ _ _ _ ⟨i⟩
  constructor
  intro a b s
  obtain ⟨j,e⟩ := R.covers i a f b k s.w
  have m (z : Σ i, R.sols i) : R.derived (R.box z.1 z.2).test := by
    unfold derived
    exact ofHoms.mk z
  have : HasLiftingProperty (R.box i j).test f := h _ (m ⟨i,j⟩)
  obtain ⟨q,r,t⟩ := (R.box i j).lift e
  exact ⟨⟨q,r,t⟩⟩

theorem complete [(monomorphisms C).IsStableUnderCobaseChange] [W.HasTwoOutOfThreeProperty]
    (t : (monomorphisms C).rlp ≤ W) : R.derived.rlp ⊓ W = (monomorphisms C).rlp :=
  le_antisymm R.detects (le_inf (antitone_rlp ((R.below t).trans inf_le_left)) t)

end Tests

end
end WeakUnits.Geometry.Recognition
