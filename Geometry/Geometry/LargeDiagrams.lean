module
public import Geometry.Horns
public import WeakUnits.MappingDetection

@[expose] public section

/-! # Simplicial sets from vertical spaces in any universe -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet
open scoped BigOperators

namespace Large
open Tamsamani Tamsamani.Transfer Rezk Rezk.Kan
open MonoidalCategory
universe u
variable {m n : ℕ} {X Y Z : Space.{u} 0}

def simplex (d : Delta m n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨d.app,fun {_ _} => d.mono _ _⟩

def delta {a b : SimplexCategory} (d : a ⟶ b) : Delta a.len b.len :=
  ⟨d.toOrderHom,fun _ _ e => d.toOrderHom.monotone e⟩

@[simp] theorem delta_simplex (d : Delta m n) : delta (simplex d) = d := rfl
@[simp] theorem simplex_delta {a b : SimplexCategory} (d : a ⟶ b) :
    simplex (delta d) = d := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

def nerve (X : Space.{u} 0) : SSet.{u} where
  obj a := X.pt () a.unop.len
  map d := ↾fun x => X.res () (delta d.unop) x
  map_id _ := by ext x; exact X.ident x
  map_comp f g := by
    ext x
    exact (X.comp () () (delta g.unop) (delta f.unop) x).symm

def large (K : SSet.{u}) : Space.{u} 0 where
  pt _ n := K _⦋n⦌
  res _ a x := K.map (simplex a).op x
  ident {p k} x := by
    change K.map (𝟙 _) x = x
    rw [K.map_id]
    rfl
  comp _ _ a b x := by
    change _ = K.map ((simplex b).op ≫ (simplex a).op) x
    rw [K.map_comp]
    rfl

def induced (f : Tamsamani.Hom X Y) : nerve X ⟶ nerve Y where
  app _ := ↾fun x => f.app x
  naturality _ _ a := by ext x; exact f.nat () (delta a.unop) x

def back {K L : SSet.{u}} (f : K ⟶ L) : Tamsamani.Hom (large K) (large L) where
  app x := f.app _ x
  nat _ d x := ConcreteCategory.congr_hom (f.naturality (simplex d).op) x

def maps (X : Space.{u} 0) (K : SSet.{u}) : Tamsamani.Hom X (large K) ≃ (nerve X ⟶ K) where
  toFun f := {
    app := fun _ => ↾fun x => f.app x
    naturality := by
      intro a b d
      ext x
      have h := f.nat (p := ()) () (delta d.unop) x
      change _ = K.map (simplex (delta d.unop)).op _ at h
      rw [simplex_delta,Quiver.Hom.op_unop] at h
      exact h
  }
  invFun f := {
    app := fun x => f.app _ x
    nat := fun _ a x => ConcreteCategory.congr_hom (f.naturality (simplex a).op) x
  }
  left_inv _ := Tamsamani.Hom.ext fun _ => rfl
  right_inv _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end Large

end
end WeakUnits.Geometry
