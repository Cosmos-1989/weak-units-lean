module
public import Geometry.SectionDeformation

@[expose] public section

/-! # Base change of a weak equivalence between fibrant objects along a fibration -/
namespace WeakUnits.Geometry.FibrantBaseChange
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty (factorizationData)
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {A B E F D : C} (i : A ⟶ B)
variable {q : B ⟶ D} {f : A ⟶ E} {j : E ⟶ D}
  (w : IsPullback i f q j)

variable (cof : ∀ {U V : C} (a : U ⟶ V), Mono a → Cofibration a)

include w in
theorem along (h : Fibration q) : Fibration f :=
  (fibration_iff _).mpr (MorphismProperty.of_isPullback w ((fibration_iff _).mp h))

include w in
theorem trivial (h : Fibration j) (l : WeakEquivalence j) : WeakEquivalence i :=
  ((mem_trivialFibrations_iff _).mp
    (MorphismProperty.of_isPullback w.flip ((mem_trivialFibrations_iff _).mpr ⟨h,l⟩))).2

include w cof in
theorem base_change (h : Fibration q) (l : WeakEquivalence j)
    (x : IsFibrant E) (y : IsFibrant D) : WeakEquivalence i := by
  let d : FibrantBrownFactorization j := Classical.choice inferInstance
  let a := pullback.fst q d.p
  let b := pullback.snd q d.p
  have p : IsPullback a b q d.p := IsPullback.of_hasPullback _ _
  have s : i ≫ q = (f ≫ d.i) ≫ d.p := by rw [Category.assoc,d.fac,w.w]
  let k := p.lift _ _ s
  have c : k ≫ a = i := p.lift_fst _ _ _
  have t : IsPullback k f b d.i := by
    apply IsPullback.of_right _ (p.lift_snd _ _ s) p
    rw [c,d.fac]
    exact w
  have m : Mono d.i := by
    have : IsSplitMono d.i := ⟨⟨d.r,d.i_r⟩⟩
    infer_instance
  have n : Mono k := MorphismProperty.of_isPullback
    (P := MorphismProperty.monomorphisms C) t.flip m
  have e := section_pullback k t d.r d.i_r (by infer_instance) (by infer_instance)
    (cof k n) (along a p h)
  have v := trivial a p (by infer_instance) (by infer_instance)
  rw [← c]
  infer_instance

end
end WeakUnits.Geometry.FibrantBaseChange
