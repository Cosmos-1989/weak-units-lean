module
public import Geometry.PrismEnds

@[expose] public section

/-! # Geometric realization takes simplicial homotopies to topological homotopies -/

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

/-- The comparison on cylinders, with endpoints given by the adjunction. -/
def realizeCylinder :
    TopCat.Homotopy ((sSetTopAdj.homEquiv _ _).symm (ι₀ ≫ H))
      ((sSetTopAdj.homEquiv _ _).symm (ι₁ ≫ H)) := by
  let p := (sSetTopAdj.homEquiv _ _).symm (intoPaths H)
  have s : p ≫ atTime B 0 = (sSetTopAdj.homEquiv _ _).symm (ι₀ ≫ H) := by
    rw [← initial,sSetTopAdj.homEquiv_naturality_right_symm]
  have t : p ≫ atTime B 1 = (sSetTopAdj.homEquiv _ _).symm (ι₁ ≫ H) := by
    rw [← terminal,sSetTopAdj.homEquiv_naturality_right_symm]
  let q : C(SSet.toTop.obj X,C(I,B)) := p.hom
  refine ⟨⟨fun x => q x.2 x.1,by fun_prop⟩,?_,?_⟩
  · exact fun x => ConcreteCategory.congr_hom s x
  exact fun x => ConcreteCategory.congr_hom t x

def realizeHomotopy {Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    TopCat.Homotopy (SSet.toTop.map f) (SSet.toTop.map g) := by
  let b := (sSetTopAdj.homEquiv _ _) (𝟙 (SSet.toTop.obj Y))
  have d := realizeCylinder (h.h ≫ b)
  rw [← Category.assoc,← Category.assoc,h.h₀,h.h₁,
    sSetTopAdj.homEquiv_naturality_left_symm,sSetTopAdj.homEquiv_naturality_left_symm] at d
  simpa only [b,Equiv.symm_apply_apply,Category.comp_id] using d

end Prism

end
end WeakUnits.Geometry
