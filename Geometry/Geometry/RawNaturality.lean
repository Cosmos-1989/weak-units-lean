module
public import Geometry.HorizontalCategory
public import Geometry.WalkingParameter

@[expose] public section

/-! # Naturality of the comparison and the hom-set formula on the full horizontal row -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Ho
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)

open MG (key fixedHom)
open SSet (Edge HomotopyCategory mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
variable {x y : Object X}

def rawAction (f : Tamsamani.Hom X Y) : raw X ⥤ raw Y :=
  mapHomotopyCategory (horizontalMap f)

theorem commutes (f : Tamsamani.Hom X Y) :
    rawAction f ⋙ projection Y = projection X ⋙ action f := by
  exact (SimplicialHo.map_comp _ _).symm.trans
    ((congrArg mapHomotopyCategory (reduce_natural f)).trans (SimplicialHo.map_comp _ _))

theorem raw_natural (d : Fibrant X) (e : Fibrant Y) (f : Tamsamani.Hom X Y)
    (x y : Object X) (p : SSet.π₀ (arrows x y)) :
    (rawAction f).map (rawArrow d x y p) =
      rawArrow e (f.app x) (f.app y) (SSet.mapπ₀ (onArrows f x y) p) := by
  induction p with
  | mk v =>
    exact (SSet.mapHomotopyCategory_map_homMk (horizontalMap f) (asEdge (x := x) (y := y) v)).trans
      (congrArg homMk (Edge.ext rfl))

theorem raw_fully_faithful (d : CSS.Complete X) (e : CSS.Complete Y)
    {f : Tamsamani.Hom X Y} (h : MG.FullyFaithful f) (u v : raw X) :
    Function.Bijective ((rawAction f).map (X := u) (Y := v)) := by
  let x : Object X := HomotopyCategory.objEquiv u
  let y : Object X := HomotopyCategory.objEquiv v
  change Function.Bijective ((rawAction f).map (X := rawObject x) (Y := rawObject y))
  apply (Function.Bijective.of_comp_iff _ (raw_bijective d x y)).mp
  rw [show (rawAction f).map ∘ rawArrow d.fibrant x y =
    rawArrow e.fibrant (f.app x) (f.app y) ∘ SSet.mapπ₀ (onArrows f x y)
    from funext (raw_natural d.fibrant e.fibrant f x y)]
  exact (raw_bijective e _ _).comp (SegalFibre.detect (h.arrows x y)).simplicial

end Ho
end
end WeakUnits.Geometry.Bisimplicial
