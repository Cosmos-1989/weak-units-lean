module
public import Geometry.EdgesOfClasses

@[expose] public section

/-! # The component description of morphisms is natural for the same functors -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Ho
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)

open Transfer (dobj)
open SSet (Edge HomotopyCategory)
open SSet.HomotopyCategory (homMk)

def action (f : Tamsamani.Hom X Y) : category X ⥤ category Y :=
  SSet.mapHomotopyCategory (onClasses f)

theorem objects (X : Space.{1} 1) : Function.Bijective (@obj X) :=
  (SSet.HomotopyCategory.objEquiv (X := classes X)).symm.bijective.comp (point_bijective X)

theorem action_obj (f : Tamsamani.Hom X Y) (x : Object X) :
    (action f).obj (obj x) = obj (f.app x) := rfl

def onArrows (f : Tamsamani.Hom X Y) (x y : Object X) :
    arrows x y ⟶ arrows (f.app x) (f.app y) := Large.induced (MG.onArrows f x y)

theorem natural_edge (f : Tamsamani.Hom X Y) (x y : Object X) (w : One.Fibre (endsOf x y)) :
    (classEdge x y w).map (onClasses f) =
      classEdge (f.app x) (f.app y) (pcMap (MG.onArrows f x y) () w) := by
  induction w using Quotient.inductionOn with
  | _ t => exact Edge.ext rfl

theorem natural (f : Tamsamani.Hom X Y) (x y : Object X) (p : SSet.π₀ (arrows x y)) :
    (action f).map (arrow x y p) =
      arrow (f.app x) (f.app y) (SSet.mapπ₀ (onArrows f x y) p) := by
  induction p with
  | mk t =>
    let w := cls (n := 0) (MG.fixedHom X x y) (p := ()) t
    exact (SSet.mapHomotopyCategory_map_homMk (onClasses f) (classEdge x y w)).trans
      (congrArg homMk (natural_edge f x y w))

theorem fully_faithful (d : CSS.Complete X) (e : CSS.Complete Y)
    {f : Tamsamani.Hom X Y} (h : MG.FullyFaithful f) (x y : category X) :
    Function.Bijective ((action f).map (X := x) (Y := y)) := by
  obtain ⟨x,rfl⟩ := (objects X).surjective x
  obtain ⟨y,rfl⟩ := (objects X).surjective y
  have j : Function.Bijective (SSet.mapπ₀ (onArrows f x y)) :=
    (SegalFibre.detect (h.arrows x y)).simplicial
  have t : Function.Bijective ((action f).map ∘ arrow x y) := by
    rw [show (action f).map ∘ arrow x y =
      arrow (f.app x) (f.app y) ∘ SSet.mapπ₀ (onArrows f x y) from funext (natural f x y)]
    exact (arrow_bijective e _ _).comp j
  exact (Function.Bijective.of_comp_iff _ (arrow_bijective d x y)).mp t

end Ho
end
end WeakUnits.Geometry.Bisimplicial
