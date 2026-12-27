module
public import Geometry.Operators
public import WeakUnits.TrivialFibrations

@[expose] public section

/-! # Fully faithful passage to Mathlib simplicial sets -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

variable {X Y Z : Pasting.Simp} {K L : SSet.{0}}

def arrow (f : Pasting.Map X Y) : diagram X ⟶ diagram Y where
  app _ := ↾fun x => f.app x
  naturality _ _ a := by ext x; exact f.natural (operator a.unop) x

def extract (f : K ⟶ L) : Pasting.Map (fromSet K) (fromSet L) where
  app x := f.app _ x
  natural a x := by
    exact ConcreteCategory.congr_hom (f.naturality (simplexHom a).op) x

@[simp] theorem arrow_id (X : Pasting.Simp) : arrow (Pasting.identity X) = 𝟙 _ := rfl

@[simp] theorem arrow_comp (f : Pasting.Map X Y) (g : Pasting.Map Y Z) :
    arrow (f.thenMap g) = arrow f ≫ arrow g := rfl

/-- The comparison is fully faithful, on all simplicial sets. -/
def homEquiv (X Y : Pasting.Simp) : Pasting.Map X Y ≃ (diagram X ⟶ diagram Y) where
  toFun := arrow
  invFun := fun f => extract f
  left_inv _ := Pasting.Map.ext fun _ => rfl
  right_inv _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The inverse also preserves every simplex and every face and degeneracy. -/
def counit (K : SSet.{0}) : diagram (fromSet K) ≅ K where
  hom := {
    app := fun _ => ↾fun x => x
    naturality := by
      intro a b f
      ext x
      change K.map (simplexHom (operator f.unop)).op x = K.map f x
      simp only [simplexHom_operator,Quiver.Hom.op_unop]
  }
  inv := {
    app := fun _ => ↾fun x => x
    naturality := by
      intro a b f
      ext x
      change K.map f x = K.map (simplexHom (operator f.unop)).op x
      simp only [simplexHom_operator,Quiver.Hom.op_unop]
  }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- Maps to an arbitrary Mathlib simplicial set, used for singular simplices. -/
def targetEquiv (X : Pasting.Simp) (K : SSet.{0}) :
    Pasting.Map X (fromSet K) ≃ (diagram X ⟶ K) where
  toFun f := arrow f ≫ (counit K).hom
  invFun f := extract f
  left_inv _ := Pasting.Map.ext fun _ => rfl
  right_inv _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end
end WeakUnits.Geometry
