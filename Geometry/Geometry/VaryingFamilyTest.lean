module
public import Geometry.FamilyWeakEquivalences
public import WeakUnits.IndexedLocalization

@[expose] public section

/-! # A fibrewise test allowing any weak equivalence of indexing spaces -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForVaryingFamilyTest : ModelCategory SSet.{0} := model

theorem every_point (x : Δ[0] ⟶ diagram S) : ∃ a : S.obj 0, x = point a := by
  refine ⟨SSet.yonedaEquiv x,SSet.yonedaEquiv.injective ?_⟩
  exact (S.constant_zero (SSet.yonedaEquiv x)).symm

theorem varying_weak {p : Pasting.Map E S} {q : Pasting.Map A B}
    (k : Pasting.KanFibration p) (l : Pasting.KanFibration q)
    (f : Pasting.Map E A) (u : Pasting.Map S B) (e : f.thenMap q = p.thenMap u)
    (d : Pasting.WeakMap u) :
    Pasting.WeakMap f ↔ ∀ x, Pasting.HEquiv (onFibre f u e x) := by
  refine ⟨fun h => fibre_weak k l f u e h d,fun r => ?_⟩
  have hp : Fibration (arrow p) := (criterion _).mpr k
  have hq : Fibration (arrow q) := (criterion _).mpr l
  apply (weak_arrow _).mp
  apply (Fibres.criterion hp hq (congrArg arrow e) ((weak_arrow _).mpr d)).mpr
  intro x T W i b j c w z a h _
  obtain ⟨y,rfl⟩ := every_point x
  rw [point_change] at z
  let s := w.isoIsPullback _ _ (at_point p y)
  let t := z.isoIsPullback _ _ (at_point q (u.app y))
  let m := arrow (onFibre f u e y)
  have wm : WeakEquivalence m := (weak_arrow _).mpr
    ((Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv (r y)))
  have eq : a ≫ t.hom = s.hom ≫ m := by
    apply (at_point q (u.app y)).hom_ext
    · have b := z.isoIsPullback_hom_fst _ _ (at_point q (u.app y))
      have g := w.isoIsPullback_hom_fst _ _ (at_point p y)
      have v : m ≫ arrow (Pasting.Arc.fibre q (u.app y)).incl =
          arrow (Pasting.Arc.fibre p y).incl ≫ arrow f := rfl
      rw [Category.assoc,b,h,Category.assoc,v,← Category.assoc,g]
    exact to_point _ _
  exact weakEquivalence_of_postcomp_of_fac eq

end Sections
end
end WeakUnits.Geometry.KanQuillen
