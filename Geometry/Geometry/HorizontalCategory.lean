module
public import Geometry.FibreHomotopies
public import Geometry.ClassNaturality

@[expose] public section

/-! # The horizontal homotopy category before and after fibre discretization -/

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

abbrev raw (X : Space.{1} 1) := (horizontal X).HomotopyCategory

def projection (X : Space.{1} 1) : raw X ⥤ category X :=
  mapHomotopyCategory (reduce X)

def rawArrow (d : Fibrant X) (x y : Object X) (p : SSet.π₀ (arrows x y)) :
    rawObject x ⟶ rawObject y :=
  descend d x y ((Large.componentEquiv (fixedHom X x y)).symm p)

theorem project_arrow (d : Fibrant X) (p : SSet.π₀ (arrows x y)) :
    (projection X).map (rawArrow d x y p) = arrow x y p :=
  descend_map d _

theorem raw_bijective (d : CSS.Complete X) (x y : Object X) :
    Function.Bijective (rawArrow d.fibrant x y) := by
  constructor
  · intro p q e
    apply (arrow_bijective d x y).1
    exact (project_arrow d.fibrant p).symm.trans
      ((congrArg (projection X).map e).trans (project_arrow d.fibrant q))
  let := Underlying.underlying d
  intro f
  obtain ⟨a,rfl⟩ := SimplicialHo.single (K := horizontal X) (x := actual x) (y := actual y) f
  obtain ⟨v,rfl⟩ := (asEdge_bijective x y).2 a
  refine ⟨Large.componentEquiv (fixedHom X x y) (cls (n := 0) (fixedHom X x y) (p := ()) v),?_⟩
  unfold rawArrow
  rw [Equiv.symm_apply_apply]
  rfl

def rawEquiv (d : CSS.Complete X) (x y : Object X) :
    SSet.π₀ (arrows x y) ≃ (rawObject x ⟶ rawObject y) :=
  Equiv.ofBijective _ (raw_bijective d x y)

theorem projection_bijective (d : CSS.Complete X) (u v : raw X) :
    Function.Bijective ((projection X).map (X := u) (Y := v)) := by
  let x : Object X := HomotopyCategory.objEquiv u
  let y : Object X := HomotopyCategory.objEquiv v
  change Function.Bijective ((projection X).map (X := rawObject x) (Y := rawObject y))
  constructor
  · intro f g h
    obtain ⟨p,rfl⟩ := (raw_bijective d x y).2 f
    obtain ⟨q,rfl⟩ := (raw_bijective d x y).2 g
    rw [project_arrow,project_arrow] at h
    rw [(arrow_bijective d x y).1 h]
  intro f
  obtain ⟨p,rfl⟩ := (arrow_bijective d x y).2 f
  exact ⟨_,project_arrow d.fibrant p⟩

theorem projection_objects (X : Space.{1} 1) :
    Function.Bijective (projection X).obj :=
  (HomotopyCategory.objEquiv (X := classes X)).symm.bijective.comp
    ((point_bijective X).comp (HomotopyCategory.objEquiv (X := horizontal X)).bijective)

theorem projection_equivalence (d : CSS.Complete X) : (projection X).IsEquivalence where
  faithful := ⟨fun {u v} => (projection_bijective d u v).1⟩
  full := ⟨fun {u v} => (projection_bijective d u v).2⟩
  essSurj := by
    constructor
    intro y
    obtain ⟨x,rfl⟩ := (projection_objects X).2 y
    exact ⟨x,⟨Iso.refl _⟩⟩

def reduction (d : CSS.Complete X) : raw X ≌ category X :=
  let := projection_equivalence d
  (projection X).asEquivalence

end Ho
end
end WeakUnits.Geometry.Bisimplicial
