module
public import Geometry.SimplexFibreCriterion
public import Geometry.ProperPullbackCube

@[expose] public section

/-! # The vertex fibre criterion for a Kan fibration between total spaces -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForFibrewiseEquivalences : ModelCategory SSet.{0} := model
namespace Fibres
variable {A B C D E F X Y : SSet.{0}} {n m : ℕ}

def OnFibres (u : E ⟶ F) (p : E ⟶ B) (q : F ⟶ C) (v : B ⟶ C) : Prop :=
  ∀ (x : Δ[0] ⟶ B) {S T : SSet.{0}} {i : S ⟶ E} {f : S ⟶ Δ[0]}
    {j : T ⟶ F} {g : T ⟶ Δ[0]}, IsPullback i f p x → IsPullback j g q (x ≫ v) →
    ∀ (a : S ⟶ T), a ≫ j = i ≫ u → a ≫ g = f → WeakEquivalence a

theorem stable : ProperPullbacks.Stable SSet.{0} :=
  fun w k e => right_proper w.flip e k

variable {u : E ⟶ F} {p : E ⟶ B} {q : F ⟶ C} {v : B ⟶ C}

theorem restrict (k : Fibration p) (l : Fibration q) (s : u ≫ q = p ≫ v)
    (a : WeakEquivalence u) (b : WeakEquivalence v) : OnFibres u p q v := by
  intro x S T i f j g w z r t d
  exact ProperPullbacks.cube stable w z (y := 𝟙 Δ[0]) t
    (d.trans (Category.comp_id _).symm) s (Category.id_comp _).symm k l a (by infer_instance) b

theorem relative {r : F ⟶ B} (c : u ≫ r = p) (k : Fibration u)
    (h : OnFibres u p r (𝟙 B)) : WeakEquivalence u := by
  rw [test k]
  intro D x i f w
  let j := pullback.fst r (x ≫ r)
  let g := pullback.snd r (x ≫ r)
  have z : IsPullback j g r (x ≫ r) := IsPullback.of_hasPullback _ _
  let m := pullback.fst u j
  let a := pullback.snd u j
  have t : IsPullback m a u j := IsPullback.of_hasPullback _ _
  have za := t.paste_vert z
  rw [c] at za
  have z' : IsPullback j g r ((x ≫ r) ≫ 𝟙 B) := by rw [Category.comp_id]; exact z
  have ha := h _ za z' a t.w.symm rfl
  let y := z.lift x (𝟙 _) (Category.id_comp _).symm
  have e : y ≫ j = x := z.lift_fst _ _ _
  have d : i ≫ u = (f ≫ y) ≫ j := by rw [Category.assoc,e,w.w]
  let b := t.lift _ _ d
  have b₁ : b ≫ m = i := t.lift_fst _ _ _
  have b₂ : b ≫ a = f ≫ y := t.lift_snd _ _ _
  have wb : IsPullback b f a y := by
    apply IsPullback.of_right _ b₂ t
    rw [b₁,e]
    exact w
  exact FibrantBaseChange.trivial f wb.flip (FibrantBaseChange.along m t k) ha

end Fibres
end
end WeakUnits.Geometry.KanQuillen
