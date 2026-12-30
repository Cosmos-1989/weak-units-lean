module
public import Geometry.BasedPointFactorization

@[expose] public section

/-! # Agreement with any fibrant replacement of the specified point -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Based
open Pasting
open Pasting.Fillers (between finish head basepoint)
variable {X Y Z : Pasting.Simp}
local instance modelForOtherPoint : ModelCategory SSet.{0} := model
variable (x : X.obj 0)
variable {E F : SSet.{0}} {p : E ⟶ diagram X} {a : F ⟶ E} {b : F ⟶ diagram Y}

theorem compare_point (k : KanObject X) (j : Δ[0] ⟶ E)
    (e : j ≫ p = Sections.point x) (w : WeakEquivalence j) (h : Fibration p) :
    ∃ r : diagram (head x) ⟶ E, stationary x ≫ r = j ∧
      r ≫ p = arrow (finish x) ∧ WeakEquivalence r := by
  obtain ⟨c,t,_,v⟩ := point_factorization x k
  have s : CommSq j (stationary x) p (arrow (finish x)) := ⟨e.trans v.symm⟩
  exact ⟨s.lift,s.fac_left,s.fac_right,weakEquivalence_of_precomp_of_fac s.fac_left⟩

theorem derived (k : KanObject X) (f : Pasting.Map Y X) (j : Δ[0] ⟶ E)
    (e : j ≫ p = Sections.point x) (w : WeakEquivalence j) (h : Fibration p)
    (v : IsPullback a b p (arrow f)) :
    ∃ u : diagram (Fillers.obstruction f x) ⟶ F,
      u ≫ b = arrow (Fork.last (finish x) f) ∧ WeakEquivalence u := by
  obtain ⟨r,_,c,d⟩ := compare_point x k j e w h
  have t := fork (finish x) f
  have m : (arrow (Fork.first (finish x) f) ≫ r) ≫ p =
      arrow (Fork.last (finish x) f) ≫ arrow f := by rw [Category.assoc,c,t.w]
  refine ⟨v.lift _ _ m,v.lift_snd _ _ _,?_⟩
  exact ProperPullbacks.cube Fibres.stable t v (y := 𝟙 _) (t := 𝟙 _)
    (v.lift_fst _ _ m) ((v.lift_snd _ _ m).trans (Category.comp_id _).symm)
    (c.trans (Category.comp_id _).symm) (by simp)
    (point_factorization x k).2.2.1 h d (by infer_instance) (by infer_instance)

end Based
end
end WeakUnits.Geometry.KanQuillen
