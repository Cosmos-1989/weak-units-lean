module
public import Geometry.ChangeOfBase

@[expose] public section

/-! # Invariance under objectwise weak equivalence of cospans with one fibrant leg -/
namespace WeakUnits.Geometry.ProperPullbacks
open CategoryTheory Limits HomotopicalAlgebra
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]

variable {F E A B F' E' A' B' : C}
  {i : F ⟶ E} {f : F ⟶ A} {p : E ⟶ B} {j : A ⟶ B}
  {i' : F' ⟶ E'} {f' : F' ⟶ A'} {p' : E' ⟶ B'} {j' : A' ⟶ B'}

theorem cube (h : Stable C) (w : IsPullback i f p j) (w' : IsPullback i' f' p' j')
    {m : F ⟶ F'} {u : E ⟶ E'} {y : A ⟶ A'} {t : B ⟶ B'}
    (a : m ≫ i' = i ≫ u) (b : m ≫ f' = f ≫ y)
    (c : u ≫ p' = p ≫ t) (d : j ≫ t = y ≫ j')
    (hp : Fibration p) (hp' : Fibration p')
    (wu : WeakEquivalence u) (wy : WeakEquivalence y) (wt : WeakEquivalence t) :
    WeakEquivalence m := by
  let z := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) j'
  have wz := ((mem_trivialCofibrations_iff z.i).mp z.hi).2
  have hz := (fibration_iff z.p).mpr z.hp
  let g := pullback.fst (p ≫ t) z.p
  let r := pullback.snd (p ≫ t) z.p
  let g' := pullback.fst p' z.p
  let r' := pullback.snd p' z.p
  have s : IsPullback g r (p ≫ t) z.p := IsPullback.of_hasPullback _ _
  have s' : IsPullback g' r' p' z.p := IsPullback.of_hasPullback _ _
  have e : j ≫ t = (y ≫ z.i) ≫ z.p := by rw [Category.assoc,z.fac,d]
  have v : i ≫ p ≫ t = (f ≫ y ≫ z.i) ≫ z.p := by
    rw [← Category.assoc,w.w,Category.assoc,e]
    simp only [Category.assoc]
  let l := s.lift _ _ v
  have l₁ : l ≫ g = i := s.lift_fst _ _ _
  have l₂ : l ≫ r = f ≫ y ≫ z.i := s.lift_snd _ _ _
  have wl := change h w s l (y ≫ z.i) l₁ l₂ e hp hz wt (by infer_instance)
  let l' := FibrantBaseChange.compare i' w' s' z.i z.fac
  have wl' : WeakEquivalence l' := h (FibrantBaseChange.square i' w' s' z.i z.fac)
    (FibrantBaseChange.along g' s' hp') wz
  have v' : (g ≫ u) ≫ p' = r ≫ z.p := by rw [Category.assoc,c,s.w]
  let x := s'.lift _ _ v'
  have x₁ : x ≫ g' = g ≫ u := s'.lift_fst _ _ _
  have x₂ : x ≫ r' = r := s'.lift_snd _ _ _
  have q : IsPullback g x u g' := by
    apply IsPullback.of_bot _ x₁.symm s'
    rw [x₂,c]
    exact s
  have wx := h q.flip (FibrantBaseChange.along r' s'.flip hz) wu
  have eq : m ≫ l' = l ≫ x := by
    apply s'.hom_ext
    · rw [Category.assoc,show l' ≫ g' = i' from s'.lift_fst _ _ _,a,
        Category.assoc,x₁,← Category.assoc,l₁]
    rw [Category.assoc,show l' ≫ r' = f' ≫ z.i from s'.lift_snd _ _ _,
      ← Category.assoc,b,Category.assoc,Category.assoc,x₂,l₂]
  exact weakEquivalence_of_postcomp_of_fac eq

end
end WeakUnits.Geometry.ProperPullbacks
