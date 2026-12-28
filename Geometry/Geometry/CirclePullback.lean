module
public import Geometry.CocycleCircleMap
public import WeakUnits.PrimitiveCycle

@[expose] public section

/-! # The singular cocycle on realization and its natural restriction -/

namespace WeakUnits.Geometry.IntegralPath
open CategoryTheory Opposite Limits
open SSet Convexity
open scoped Simplicial BigOperators
open Pasting Pasting.Integral
noncomputable section
variable {X Y : Pasting.Simp} {m n : ℕ}

namespace Period
open Theta.Strings (endpoints triangle arrow_ext)
variable (w : Cocycle X)

def detector : space X ⟶ circle := adj X circle (simplicial w)

def expansion : Cocycle (Geometry.singular (space X)) :=
  winding.pull (extract (TopCat.toSSet.map (detector w)))

theorem factor :
    (universal X).thenMap (extract (TopCat.toSSet.map (detector w))) = simplicial w := by
  apply (adj _ _).injective
  rw [adj_post,universal_eq,Category.id_comp]
  rfl

theorem restriction : (expansion w).pull (universal X) = w := by
  have a : ((expansion w).pull (universal X)).value = w.value := by
    funext e
    change winding.value (((universal X).thenMap
      (extract (TopCat.toSSet.map (detector w)))).app e) = _
    rw [factor,recovers]
  exact (show ∀ (a b : Cocycle X), a.value = b.value → a = b by
    rintro ⟨a,h⟩ ⟨b,k⟩ q
    cases q
    rfl) _ _ a

theorem periods (a : H₁ X) :
    (expansion w).pair (push (universal X) a) = w.pair a := by
  rw [← adjoint,restriction]

def primitive (a : Integral.Primitive X) :
    Integral.Primitive (Geometry.singular (space X)) where
  cycle := a.cycle.image (universal X)
  cocycle := expansion a.cocycle
  period := by rw [← push_class,periods,a.period]

theorem affine_natural (f : Pasting.Map Y X) (s : Y.obj n) :
    affine (w.pull f) s = affine w (f.app s) := by
  ext p
  change (∑ i, p.weights i * (height (w.pull f) s i : ℝ)) =
    ∑ i, p.weights i * (height w (f.app s) i : ℝ)
  apply Finset.sum_congr rfl
  intro i _
  simp only [height,Cocycle.pull,f.natural]

theorem detector_natural (f : Pasting.Map Y X) :
    detector (w.pull f) = realize f ≫ detector w := by
  rw [detector,detector,← adj_pre]
  apply congrArg (adj _ _)
  apply Pasting.Map.ext
  intro k x
  apply (circle.toSSetObjEquiv _).injective
  ext p
  change (affine (w.pull f) x p : Circle) = (affine w (f.app x) p : Circle)
  rw [affine_natural]

theorem natural (f : Pasting.Map Y X) :
    expansion (w.pull f) = (expansion w).pull (extract (TopCat.toSSet.map (realize f))) := by
  rw [expansion,detector_natural,TopCat.toSSet.map_comp]
  rfl

end Period

end
end WeakUnits.Geometry.IntegralPath
