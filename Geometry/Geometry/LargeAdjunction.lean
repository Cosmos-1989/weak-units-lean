module
public import Geometry.LargeKan
public import Geometry.RealizeCylinder

@[expose] public section

/-! # The realization adjunction on large vertical spaces -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet
open scoped BigOperators

namespace Large
open Tamsamani Tamsamani.Transfer Rezk Rezk.Kan
open MonoidalCategory
variable {X Y Z : Space.{1} 0}
variable {A B : TopCat.{1}}

abbrev space (X : Space.{1} 0) : TopCat.{1} := SSet.toTop.obj (nerve X)
abbrev realize (f : Tamsamani.Hom X Y) : space X ⟶ space Y := SSet.toTop.map (induced f)

def adj (X : Space.{1} 0) (B : TopCat.{1}) :
    Tamsamani.Hom X (singular B) ≃ (space X ⟶ B) :=
  (maps _ _).trans (sSetTopAdj.homEquiv _ _).symm

theorem adj_pre (f : Tamsamani.Hom X Y) (u : Tamsamani.Hom Y (singular B)) :
    adj X B (f.comp u) = realize f ≫ adj Y B u :=
  sSetTopAdj.homEquiv_naturality_left_symm (induced f) (maps _ _ u)

theorem adj_post (u : Tamsamani.Hom X (singular A)) (g : A ⟶ B) :
    adj X B (u.comp (back (TopCat.toSSet.map g))) = adj X A u ≫ g :=
  sSetTopAdj.homEquiv_naturality_right_symm (maps _ _ u) g

def prism (h : Tamsamani.Hom (cylinder X) (singular B)) :
    nerve X ⊗ Δ[1] ⟶ TopCat.toSSet.obj B where
  app _ := ↾fun z => h.app (p := ()) (delta (stdSimplex.objEquiv z.2),z.1)
  naturality a b d := by
    ext z
    have e := h.nat (p := ()) (q := ()) () (delta d.unop)
      (delta (stdSimplex.objEquiv z.2),z.1)
    change _ = (TopCat.toSSet.obj B).map (simplex (delta d.unop)).op _ at e
    rw [simplex_delta,Quiver.Hom.op_unop] at e
    exact e

theorem adj_homotopic {f g : Tamsamani.Hom X (singular B)} (h : Homotopic f g) :
    ContinuousMap.Homotopic (adj _ _ f).hom (adj _ _ g).hom := by
  induction h with
  | edge e => exact ⟨Prism.realizeCylinder (prism e)⟩
  | refl => exact ContinuousMap.Homotopic.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih j => exact ih.trans j

end Large

end
end WeakUnits.Geometry
