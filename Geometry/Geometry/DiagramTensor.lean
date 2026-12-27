module
public import Geometry.DiagramEquivalence
public import WeakUnits.VerticalParameters

@[expose] public section

/-! # The tensor with a simplicial parameter is the pointwise cartesian product -/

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

def tensor (A : Diagram.{u}) (K : SSet.{u}) : Diagram.{u} where
  obj a := A.obj a ⊗ K
  map d := A.map d ▷ K
  map_id a := by rw [A.map_id,id_whiskerRight]
  map_comp d e := by rw [A.map_comp,comp_whiskerRight]

def tensorMap (f : A ⟶ B) (g : K ⟶ L) : tensor A K ⟶ tensor B L where
  app a := f.app a ⊗ₘ g
  naturality a b d := by
    change (A.map d ▷ K) ≫ (f.app b ⊗ₘ g) = (f.app a ⊗ₘ g) ≫ (B.map d ▷ L)
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,f.naturality]

theorem tensorMap_comp (f : A ⟶ B) (g : B ⟶ C) {M : SSet.{u}} (u : K ⟶ L) (v : L ⟶ M) :
    tensorMap (f ≫ g) (u ≫ v) = tensorMap f u ≫ tensorMap g v := rfl

abbrev product (X : Space.{u} 1) (K : SSet.{u}) := prod X (vert 1 (Large.large K))

def tensorIso (X : Space.{u} 1) (K : SSet.{u}) :
    write (product X K) ≅ tensor (write X) K :=
  NatIso.ofComponents (fun a =>
    NatIso.ofComponents (fun b =>
      (show ((write (product X K)).obj a).obj b ≃ ((tensor (write X) K).obj a).obj b
        from Equiv.refl _).toIso)
      (fun {b c} d => by
        apply ConcreteCategory.hom_ext
        intro x
        refine Prod.ext rfl ?_
        change K.map (simplex (delta d.unop)).op x.2 = K.map d x.2
        rw [Large.simplex_delta,Quiver.Hom.op_unop]))
    (fun {a b} d => by
      apply SSet.hom_ext
      intro c
      apply ConcreteCategory.hom_ext
      intro x
      refine Prod.ext rfl ?_
      change K.map (𝟙 c) x.2 = x.2
      rw [K.map_id]
      rfl)

def parameter (A : Diagram.{u}) (K : SSet.{u}) :
    write (product (read A) K) ≅ tensor A K :=
  (tensorIso _ _).trans {
    hom := tensorMap (counit A).hom (𝟙 K)
    inv := tensorMap (counit A).inv (𝟙 K)
    hom_inv_id := rfl
    inv_hom_id := rfl }

def parameterMaps (A B : Diagram.{u}) (K : SSet.{u}) :
    Tamsamani.Hom (product (read A) K) (read B) ≃ (tensor A K ⟶ B) :=
  (adj _ _).trans (Iso.homCongr (parameter A K) (Iso.refl _))

end
end WeakUnits.Geometry.Bisimplicial
