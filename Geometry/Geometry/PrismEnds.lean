module
public import Geometry.PathFamily

@[expose] public section

/-! # The assembled paths have the prescribed endpoints -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

open MonoidalCategory
open scoped unitInterval

variable {X : SSet.{u}} {B : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj B)

def atTime (B : TopCat.{u}) (t : I) : pathsIn B ⟶ B :=
  TopCat.ofHom ⟨fun f : C(I,B) => f t, by fun_prop⟩

def fixedTime (n : ℕ) (i : Fin 2) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ => i,monotone_const⟩

theorem endpoint (x : X _⦋n⦌) (w : Point n) (t : I) (i : Fin 2)
    (h : StdSimplex.homeomorphI.symm t = StdSimplex.single i) :
    paths H x w t =
      B.toSSetObjEquiv (op ⦋n⦌)
        (H.app (op ⦋n⦌) (x,stdSimplex.objEquiv.symm (fixedTime n i))) w := by
  have e := assembly (evaluate H x) (𝟙 ⦋n⦌) (fixedTime n i) w
  have r : StdSimplex.map (𝟙 ⦋n⦌) w = w := StdSimplex.map_id _
  have s : StdSimplex.map (fixedTime n i) w = StdSimplex.single i := StdSimplex.map_const w i
  rw [r,s] at e
  change assemble (evaluate H x) (w,StdSimplex.homeomorphI.symm t) = _
  rw [h,e]
  simp only [evaluate,op_id]
  rw [X.map_id]
  rfl

theorem initial :
    intoPaths H ≫ TopCat.toSSet.map (atTime B 0) = ι₀ ≫ H := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply (B.toSSetObjEquiv _).injective
  exact ContinuousMap.ext fun w => endpoint H x w 0 0 StdSimplex.homeomorphI_symm_zero

theorem terminal :
    intoPaths H ≫ TopCat.toSSet.map (atTime B 1) = ι₁ ≫ H := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply (B.toSSetObjEquiv _).injective
  exact ContinuousMap.ext fun w => endpoint H x w 1 1 StdSimplex.homeomorphI_symm_one

end Prism

end
end WeakUnits.Geometry
