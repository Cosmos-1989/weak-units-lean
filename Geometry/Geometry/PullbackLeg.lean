module
public import Geometry.FibrantPullback

@[expose] public section

/-! # The canonical comparison after replacing the other leg of a pullback -/
namespace WeakUnits.Geometry.FibrantBaseChange
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty (factorizationData)
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {A B E F D : C} (i : A ⟶ B)
variable {q : B ⟶ D} {f : A ⟶ E} {j : E ⟶ D}
  (w : IsPullback i f q j)
variable {T : C} {a : T ⟶ B} {b : T ⟶ F} {k : F ⟶ D}
  (v : IsPullback a b q k) (r : E ⟶ F) (e : r ≫ k = j)

section
omit [ModelCategory C]
include w e in
theorem compatible : i ≫ q = (f ≫ r) ≫ k := by
  rw [w.w,Category.assoc,e]

abbrev compare := v.lift _ _ (compatible i w r e)

theorem first : compare i w v r e ≫ a = i := v.lift_fst _ _ _
theorem second : compare i w v r e ≫ b = f ≫ r := v.lift_snd _ _ _

theorem square : IsPullback (compare i w v r e) f b r := by
  apply IsPullback.of_right _ (second i w v r e) v
  rw [first,e]
  exact w

end

theorem leg (cof : ∀ {U V : C} (a : U ⟶ V), Mono a → Cofibration a)
    (h : Fibration q) (w₀ : WeakEquivalence r) (x : IsFibrant E) (y : IsFibrant F) :
    WeakEquivalence (compare i w v r e) :=
  base_change _ (square i w v r e) cof (along a v h) w₀ x y

theorem replace (cof : ∀ {U V : C} (a : U ⟶ V), Mono a → Cofibration a)
    (h : Fibration q) (w₀ : WeakEquivalence r) (x : IsFibrant E) (y : IsFibrant D)
    (l : Fibration k) : WeakEquivalence (compare i w v r e) :=
  leg i w v r e cof h w₀ x (isFibrant_of_fibration k)

end
end WeakUnits.Geometry.FibrantBaseChange
