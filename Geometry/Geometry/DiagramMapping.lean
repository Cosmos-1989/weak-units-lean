module
public import Geometry.DiagramTensor
public import Geometry.LargeLifts
public import WeakUnits.FamilyAdjunction

@[expose] public section

/-! # Simplicial mapping sets for arbitrary Mathlib simplicial spaces -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

variable {A B C : Diagram.{u}}

open MonoidalCategory
open Rezk.Kan (prod vert prodMap)
variable {K L : SSet.{u}}

open Rezk.Kan (MapSpace enclose unpack enclose_unpack unpack_enclose)

abbrev Mapping (A B : Diagram.{u}) := Large.nerve (MapSpace (read A) (read B))

def pre (f : A ⟶ B) (C : Diagram.{u}) : Mapping B C ⟶ Mapping A C :=
  Large.induced (Rezk.Kan.restrict (readMap f) (read C))

def post (A : Diagram.{u}) (g : B ⟶ C) : Mapping A B ⟶ Mapping A C :=
  Large.induced (Rezk.Kan.zeroMap (Rezk.Kan.post (read A) (readMap g)))

theorem pre_id (A B : Diagram.{u}) : pre (𝟙 A) B = 𝟙 _ := rfl
theorem pre_comp (f : A ⟶ B) (g : B ⟶ C) (D : Diagram.{u}) :
    pre (f ≫ g) D = pre g D ≫ pre f D := rfl

def families (X Y : Space.{u} 1) (K : SSet.{u}) :
    Tamsamani.Hom (Large.large K) (MapSpace X Y) ≃ Tamsamani.Hom (product X K) Y where
  toFun := unpack
  invFun := enclose
  left_inv := enclose_unpack
  right_inv := unpack_enclose

/-- Universal property for all simplicial parameters with the pointwise
cartesian product, natural separately in all three variables. -/
def represent (A B : Diagram.{u}) (K : SSet.{u}) :
    (K ⟶ Mapping A B) ≃ (tensor A K ⟶ B) :=
  ((Large.intoNerve K _).symm.trans (families _ _ K)).trans (parameterMaps A B K)

theorem represent_parameter (f : K ⟶ Mapping A B) (g : L ⟶ K) :
    represent A B L (g ≫ f) = tensorMap (𝟙 A) g ≫ represent A B K f := rfl

theorem represent_pre (f : K ⟶ Mapping A B) (g : C ⟶ A) :
    represent C B K (f ≫ pre g B) = tensorMap g (𝟙 K) ≫ represent A B K f := rfl

theorem represent_post (f : K ⟶ Mapping A B) (g : B ⟶ C) :
    represent A C K (f ≫ post A g) = represent A B K f ≫ g := rfl

theorem pre_post (f : A ⟶ B) {D : Diagram.{u}} (g : C ⟶ D) :
    pre f C ≫ post A g = post B g ≫ pre f D := rfl

end
end WeakUnits.Geometry.Bisimplicial
