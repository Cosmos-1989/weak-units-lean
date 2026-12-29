module
public import Geometry.NaturalParameterMaps

@[expose] public section

/-! # The parameter diagram is naturally the pointwise cartesian product -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T U : J ⥤ PositiveDiagram W} {K L : SSet.{0}}

open MonoidalCategory

def tensorValue (X : PositiveDiagram W) (K : SSet.{0}) : PositiveDiagram W where
  obj t := X.obj t ⊗ K
  map f := X.map f ▷ K
  map_id t := by rw [X.map_id,id_whiskerRight]
  map_comp f g := by rw [X.map_comp,comp_whiskerRight]

def tensorMap {X Y : PositiveDiagram W} (p : X ⟶ Y) (u : K ⟶ L) :
    tensorValue X K ⟶ tensorValue Y L where
  app t := p.app t ⊗ₘ u
  naturality x y f := by
    change (X.map f ▷ K) ≫ (p.app y ⊗ₘ u) = (p.app x ⊗ₘ u) ≫ (Y.map f ▷ L)
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,p.naturality]

def tensorDiagram (T : J ⥤ PositiveDiagram W) (K : SSet.{0}) : J ⥤ PositiveDiagram W where
  obj a := tensorValue (T.obj a) K
  map f := tensorMap (T.map f) (𝟙 K)
  map_id a := by rw [T.map_id]; rfl
  map_comp f g := by rw [T.map_comp]; rfl

def pointwise (M : Source (Index J) (Augmented.cat W)) (K : SSet.{0}) :
    params M K ≅ tensorDiagram (nerve M) K :=
  NatIso.ofComponents (fun a =>
    NatIso.ofComponents (fun t =>
      (show ((params M K).obj a).obj t ≅ ((nerve M).obj a).obj t ⊗ K from
        (Iso.refl (((nerve M).obj a).obj t)) ⊗ᵢ (counit K))) (fun _ => rfl))
    (fun _ => rfl)

def representProduct (h : EmptyAt (discreteData M)) (T : J ⥤ PositiveDiagram W) (K : SSet.{0}) :
    (K ⟶ Mapping M T) ≃ (tensorDiagram (nerve M) K ⟶ T) :=
  (represent h T K).trans (Iso.homCongr (pointwise M K) (Iso.refl T))

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
