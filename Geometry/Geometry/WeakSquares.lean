module
public import Geometry.SmallFactorizations

@[expose] public section

/-! # Factoring a square through a weak monomorphism by pushing out its source -/
namespace WeakUnits.Geometry.Recognition
open CategoryTheory Limits Opposite MorphismProperty
noncomputable section
variable {C : Type 1} [Category.{0} C] {A B X Y : C}

variable {W : MorphismProperty C} {u : A ⟶ B}
/-- A possible factor of a square with fixed left side. -/
structure Box (W : MorphismProperty C) (u : A ⟶ B) where
  dom : C
  cod : C
  edge : dom ⟶ cod
  weak : W edge
  top : A ⟶ dom
  bot : B ⟶ cod
  comm : top ≫ edge = u ≫ bot

namespace Box

def Through (s : Box W u) (a : A ⟶ X) (f : X ⟶ Y) (b : B ⟶ Y) : Prop :=
  ∃ (p : s.dom ⟶ X) (q : s.cod ⟶ Y),
    s.top ≫ p = a ∧ s.bot ≫ q = b ∧ s.edge ≫ q = p ≫ f

variable [HasPushouts C] [HasFactorization (monomorphisms C) (monomorphisms C).rlp]
    (s : Box W u)

def attach : pushout u s.top ⟶ s.cod :=
  pushout.desc s.bot s.edge s.comm.symm

abbrev factor := factorizationData (monomorphisms C) (monomorphisms C).rlp s.attach

def test : s.dom ⟶ s.factor.Z := pushout.inr _ _ ≫ s.factor.i

def across : B ⟶ s.factor.Z := pushout.inl _ _ ≫ s.factor.i

theorem square : u ≫ s.across = s.top ≫ s.test := by
  unfold across test
  rw [← Category.assoc,pushout.condition,Category.assoc]

theorem recovers : s.test ≫ s.factor.p = s.edge := by
  unfold test
  rw [Category.assoc,s.factor.fac,attach,pushout.inr_desc]

theorem recovers_bot : s.across ≫ s.factor.p = s.bot := by
  unfold across
  rw [Category.assoc,s.factor.fac,attach,pushout.inl_desc]

theorem weak_test [W.HasTwoOutOfThreeProperty] (h : (monomorphisms C).rlp ≤ W) :
    W s.test :=
  W.of_postcomp s.test s.factor.p (h _ s.factor.hp) (s.recovers.symm ▸ s.weak)

theorem mono_test [(monomorphisms C).IsStableUnderCobaseChange] (h : Mono u) :
    Mono s.test := by
  have hi : Mono s.factor.i := s.factor.hi
  have hj : Mono (pushout.inr u s.top) :=
    (monomorphisms C).of_isPushout (IsPushout.of_hasPushout u s.top).flip h
  unfold test
  infer_instance

theorem lift {a : A ⟶ X} {f : X ⟶ Y} {b : B ⟶ Y}
    (d : s.Through a f b) [HasLiftingProperty s.test f] :
    ∃ t : B ⟶ X, u ≫ t = a ∧ t ≫ f = b := by
  obtain ⟨p,q,rfl,rfl,e⟩ := d
  have sq : CategoryTheory.CommSq p s.test f (s.factor.p ≫ q) :=
    ⟨by rw [← Category.assoc,s.recovers,e]⟩
  refine ⟨s.across ≫ sq.lift,?_,?_⟩
  · rw [← Category.assoc,s.square,Category.assoc,sq.fac_left]
  rw [Category.assoc,sq.fac_right,← Category.assoc,s.recovers_bot]

end Box

end
end WeakUnits.Geometry.Recognition
