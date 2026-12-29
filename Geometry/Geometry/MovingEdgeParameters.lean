module
public import Geometry.MathlibPrescribedPrism
public import WeakUnits.FixedEndpointEquations

@[expose] public section

/-! # Families of paths with both ends prescribed and arbitrary simplicial parameters -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue tensorMap)
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

def moving (K : SSet.{0}) (X : Pasting.Simp) :
    (K ⟶ diagram X) ≃ Pasting.Map (fromSet K) X :=
  (Small.maps K (diagram X)).symm

def cylinder (K : SSet.{0}) :
    Δ[1] ⊗ K ≅ diagram (Theta.times (Pasting.simplex 1) (fromSet K)) :=
  Small.disk 1 ⊗ᵢ (Geometry.counit K).symm

def free (K : SSet.{0}) (X : Pasting.Simp) :
    Pasting.Map (Theta.times (Pasting.simplex 1) (fromSet K)) X ≃ (Δ[1] ⊗ K ⟶ diagram X) :=
  (homEquiv _ _).trans (Iso.homCongr (cylinder K).symm (Iso.refl _))

theorem free_end (j : Fin 2) (u : Pasting.Map (Theta.times (Pasting.simplex 1) (fromSet K)) U) :
    (moving K U).symm ((atParam (fromSet K) j).thenMap u) =
      endAt K j ≫ free K U u := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

theorem free_const (x : U.obj 0) :
    (moving K U).symm (steady (fromSet K) x) = SSet.const (Y := diagram U) x := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

def Homotopy (e : Fin 2 → U.obj 0) (K : SSet.{0}) :=
  {u : Δ[1] ⊗ K ⟶ diagram U // ∀ j, endAt K j ≫ u = SSet.const (e j)}

end Prescribed
end
end WeakUnits.Geometry.Sites
