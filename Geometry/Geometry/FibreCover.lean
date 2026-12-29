module
public import Geometry.TotalFibreTest

@[expose] public section

/-! # Testing over a weakly equivalent source of points and with arbitrary pullback choices -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForFibreCover : ModelCategory SSet.{0} := model
namespace Fibres
variable {A B C D E F X Y : SSet.{0}} {n m : ℕ}

variable {u : E ⟶ F} {p : E ⟶ B} {q : F ⟶ C} {v : B ⟶ C}

theorem cover (k : Fibration p) (l : Fibration q) (s : u ≫ q = p ≫ v)
    (e : WeakEquivalence v) {w : A ⟶ B} (r : WeakEquivalence w)
    (h : ∀ (x : Δ[0] ⟶ A) {S T : SSet.{0}} {i : S ⟶ E} {f : S ⟶ Δ[0]}
        {j : T ⟶ F} {g : T ⟶ Δ[0]}, IsPullback i f p (x ≫ w) →
        IsPullback j g q ((x ≫ w) ≫ v) →
        ∀ (a : S ⟶ T), a ≫ j = i ≫ u → a ≫ g = f → WeakEquivalence a) :
    WeakEquivalence u := by
  let m := pullback.fst p w
  let b := pullback.snd p w
  have t : IsPullback m b p w := IsPullback.of_hasPullback _ _
  have wm := stable t k r
  have c : (m ≫ u) ≫ q = b ≫ w ≫ v := by rw [Category.assoc,s,← Category.assoc,t.w,Category.assoc]
  suffices mu : WeakEquivalence (m ≫ u) from
    weakEquivalence_of_precomp_of_fac (show m ≫ u = m ≫ u from rfl)
  rw [criterion (FibrantBaseChange.along _ t k) l c (by infer_instance)]
  intro x S T i f j g z y a a₁ a₂
  rw [← Category.assoc] at y
  exact h x (z.paste_horiz t) y a (by rw [Category.assoc,a₁]) a₂

theorem compare {L S T S' T' : SSet.{0}} {x : Δ[0] ⟶ B} {z : L ⟶ B}
    {i : S ⟶ E} {f : S ⟶ Δ[0]} {j : T ⟶ F} {g : T ⟶ Δ[0]} {a : S ⟶ T}
    {i' : S' ⟶ E} {f' : S' ⟶ L} {j' : T' ⟶ F} {g' : T' ⟶ L} {a' : S' ⟶ T'}
    (k : Fibration p) (l : Fibration q) (b : Δ[0] ⟶ L)
    (d : b ≫ z = x) (e : WeakEquivalence b)
    (w : IsPullback i f p x) (t : IsPullback j g q (x ≫ v))
    (w' : IsPullback i' f' p z) (t' : IsPullback j' g' q (z ≫ v))
    (a₁ : a ≫ j = i ≫ u) (a₂ : a ≫ g = f)
    (c₁ : a' ≫ j' = i' ≫ u) (c₂ : a' ≫ g' = f') (r : WeakEquivalence a') :
    WeakEquivalence a := by
  let m := FibrantBaseChange.compare i w w' b d
  have d' : b ≫ z ≫ v = x ≫ v := by rw [← Category.assoc,d]
  let n := FibrantBaseChange.compare j t t' b d'
  have wm : WeakEquivalence m := stable (FibrantBaseChange.square i w w' b d)
    (FibrantBaseChange.along _ w' k) e
  have wn : WeakEquivalence n := stable (FibrantBaseChange.square j t t' b d')
    (FibrantBaseChange.along _ t' l) e
  have q₁ : a ≫ n = m ≫ a' := by
    apply t'.hom_ext
    · rw [Category.assoc,show n ≫ j' = j from t'.lift_fst _ _ _,a₁,Category.assoc,c₁,
        ← Category.assoc,show m ≫ i' = i from w'.lift_fst _ _ _]
    rw [Category.assoc,show n ≫ g' = g ≫ b from t'.lift_snd _ _ _,← Category.assoc,a₂,
      Category.assoc,c₂,show m ≫ f' = f ≫ b from w'.lift_snd _ _ _]
  exact weakEquivalence_of_postcomp_of_fac q₁

end Fibres
end
end WeakUnits.Geometry.KanQuillen
