module
public import Geometry.PresheafProperness
public import Geometry.PullbackLeg

@[expose] public section

/-! # Simultaneous change of a parameter and the base of a fibration -/
namespace WeakUnits.Geometry.ProperPullbacks
open CategoryTheory Limits HomotopicalAlgebra
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]

def Stable (C : Type u) [Category.{v} C] [ModelCategory C] : Prop :=
  ∀ {F E A B : C} {i : F ⟶ E} {f : F ⟶ A} {p : E ⟶ B} {j : A ⟶ B},
    IsPullback i f p j → Fibration p → WeakEquivalence j → WeakEquivalence i

variable {F E A B Q Y D : C} {i : F ⟶ E} {f : F ⟶ A} {p : E ⟶ B} {j : A ⟶ B}
    {t : B ⟶ D} {k : Y ⟶ D} {a : Q ⟶ E} {b : Q ⟶ Y}

/-- The map from the old parameter to the new one is a weak equivalence.
The new base is allowed to change by an independent weak equivalence. -/
theorem change (h : Stable C) (w : IsPullback i f p j) (v : IsPullback a b (p ≫ t) k)
    (m : F ⟶ Q) (y : A ⟶ Y) (l : m ≫ a = i) (r : m ≫ b = f ≫ y)
    (d : j ≫ t = y ≫ k) (hp : Fibration p) (hk : Fibration k)
    (wt : WeakEquivalence t) (wy : WeakEquivalence y) : WeakEquivalence m := by
  let c := pullback.fst t k
  let e := pullback.snd t k
  have u : IsPullback c e t k := IsPullback.of_hasPullback _ _
  let s := u.lift j y d
  have sc : s ≫ c = j := u.lift_fst _ _ _
  have se : s ≫ e = y := u.lift_snd _ _ _
  have we := h u.flip hk wt
  have ws : WeakEquivalence s := weakEquivalence_of_postcomp_of_fac se
  have d' : (a ≫ p) ≫ t = b ≫ k := by rw [Category.assoc,v.w]
  let z := u.lift _ _ d'
  have zc : z ≫ c = a ≫ p := u.lift_fst _ _ _
  have ze : z ≫ e = b := u.lift_snd _ _ _
  have v' : IsPullback a z p c := by
    apply IsPullback.of_bot _ zc.symm u
    rw [ze]
    exact v
  have mz : m ≫ z = f ≫ s := by
    apply u.hom_ext
    · rw [Category.assoc,zc,← Category.assoc,l,Category.assoc,sc,w.w]
    rw [Category.assoc,ze,r,Category.assoc,se]
  have v'' : IsPullback m f z s := by
    apply IsPullback.of_right _ mz v'
    rw [l,sc]
    exact w
  exact h v'' (FibrantBaseChange.along a v' hp) ws

end
end WeakUnits.Geometry.ProperPullbacks
