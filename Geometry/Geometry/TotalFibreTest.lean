module
public import Geometry.FibrewiseEquivalences

@[expose] public section

/-! # Detection of weak equivalences by all strict fibres of maps between Kan fibrations -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForTotalFibreTest : ModelCategory SSet.{0} := model
namespace Fibres
variable {A B C D E F X Y : SSet.{0}} {n m : ℕ}

variable {p : E ⟶ B} {q : F ⟶ B} {u : E ⟶ F}

theorem fixed (k : Fibration p) (l : Fibration q) (s : u ≫ q = p) :
    WeakEquivalence u ↔ OnFibres u p q (𝟙 B) := by
  refine ⟨fun e => restrict k l (s.trans (Category.comp_id _).symm) e (by infer_instance),fun h => ?_⟩
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{0})
    (HomotopicalAlgebra.fibrations SSet.{0}) u
  have wi := ((mem_trivialCofibrations_iff _).mp d.hi).2
  have kr := (fibration_iff _).mpr d.hp
  have ku : Fibration (d.p ≫ q) := by infer_instance
  have c : d.i ≫ d.p ≫ q = p ≫ 𝟙 B := by rw [← Category.assoc,d.fac,s,Category.comp_id]
  have we := restrict k ku c wi (by infer_instance)
  suffices wp : WeakEquivalence d.p by rw [← d.fac]; infer_instance
  apply relative (p := d.p ≫ q) rfl kr
  intro x S T i f j g z y a a₁ a₂
  let m := pullback.fst p x
  let b := pullback.snd p x
  have t : IsPullback m b p x := IsPullback.of_hasPullback _ _
  have eq : (m ≫ d.i) ≫ d.p ≫ q = b ≫ x := by rw [Category.assoc,c,Category.comp_id,t.w]
  let r := z.lift _ _ eq
  have r₁ : r ≫ i = m ≫ d.i := z.lift_fst _ _ _
  have r₂ : r ≫ f = b := z.lift_snd _ _ _
  have wr := we x t (by rw [Category.comp_id]; exact z) r r₁ r₂
  have wra := h x t y (r ≫ a)
    (by rw [Category.assoc,a₁,← Category.assoc,r₁,Category.assoc,d.fac])
    (by rw [Category.assoc,a₂,r₂])
  exact weakEquivalence_of_precomp_of_fac (show r ≫ a = r ≫ a from rfl)

theorem criterion {q' : F ⟶ C} {v : B ⟶ C} (k : Fibration p) (l : Fibration q')
    (s : u ≫ q' = p ≫ v) (e : WeakEquivalence v) :
    WeakEquivalence u ↔ OnFibres u p q' v := by
  refine ⟨fun w => restrict k l s w e,fun h => ?_⟩
  let i := pullback.fst q' v
  let f := pullback.snd q' v
  have z : IsPullback i f q' v := IsPullback.of_hasPullback _ _
  let r := z.lift _ _ s
  have r₁ : r ≫ i = u := z.lift_fst _ _ _
  have r₂ : r ≫ f = p := z.lift_snd _ _ _
  have wi := stable z l e
  suffices wr : WeakEquivalence r by rw [← r₁]; infer_instance
  rw [fixed k (FibrantBaseChange.along _ z l) r₂]
  intro x S T m b j g t y a a₁ a₂
  rw [Category.comp_id] at y
  exact h x t (y.paste_horiz z) a
    (by rw [← Category.assoc,a₁,Category.assoc,r₁]) a₂

end Fibres
end
end WeakUnits.Geometry.KanQuillen
