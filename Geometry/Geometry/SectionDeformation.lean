module
public import Geometry.RelativeFold

@[expose] public section

/-! # Pulling a section of a trivial fibration back along a fibration -/
namespace WeakUnits.Geometry.FibrantBaseChange
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty (factorizationData)
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {A B E F D : C} (i : A ⟶ B)
variable {q : B ⟶ D} {f : A ⟶ E} {j : E ⟶ D}
    (w : IsPullback i f q j) (r : D ⟶ E) (e : j ≫ r = 𝟙 E)
    (t : Fibration r) (v : WeakEquivalence r)

include w e t v in
theorem deform : ∃ l : cylinder i ⟶ D, start i ≫ l = q ∧ finish i ≫ l = q ≫ r ≫ j := by
  have matchEnds : i ≫ q = i ≫ q ≫ r ≫ j := by
    rw [← Category.assoc,w.w,Category.assoc,← Category.assoc j r,e,Category.id_comp]
  let b := pushout.desc q (q ≫ r ≫ j) matchEnds
  have h : Cofibration (data i).i := (cofibration_iff _).mpr (data i).hi
  have s : CommSq b (data i).i r ((data i).p ≫ q ≫ r) := by
    constructor
    rw [← Category.assoc,(data i).fac,fold]
    apply pushout.hom_ext <;> simp [b,e]
  refine ⟨s.lift,?_,?_⟩
  · rw [start,Category.assoc,s.fac_left]
    exact pushout.inl_desc _ _ _
  rw [finish,Category.assoc,s.fac_left]
  exact pushout.inr_desc _ _ _

include w e t v in
theorem section_pullback (h : Cofibration i) (k : Fibration q) :
    WeakEquivalence i := by
  obtain ⟨l,a,b⟩ := deform i w r e t v
  obtain ⟨m,n,o⟩ := endpoints i h
  have s : CommSq (𝟙 B) (start i) q l := ⟨by rw [a,Category.id_comp]⟩
  have x : (finish i ≫ s.lift) ≫ q = (q ≫ r) ≫ j := by
    rw [Category.assoc,s.fac_right,b,Category.assoc]
  refine retract i (w.lift _ _ x) ?_ ?_
  · apply w.hom_ext
    · rw [Category.assoc,w.lift_fst,← Category.assoc,← stationary,Category.assoc,
        s.fac_left,Category.comp_id,Category.id_comp]
    rw [Category.assoc,w.lift_snd,← Category.assoc,w.w,Category.assoc,e,
      Category.comp_id,Category.id_comp]
  rw [w.lift_fst]
  have := weakEquivalence_of_precomp_of_fac s.fac_left
  infer_instance

end
end WeakUnits.Geometry.FibrantBaseChange
