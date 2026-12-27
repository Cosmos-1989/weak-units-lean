module
public import Geometry.HorizontalEdges

@[expose] public section

/-! # Quotienting horizontal edges by vertical paths in the fibre -/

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

theorem small_face (i : Fin 3) (z : X.pt (key 2) 0) :
    (horizontal X).δ i z = X.res (MG.op (Rows.skip i)) (Delta.ident 0) z := by
  have r : delta (SimplexCategory.δ i) = Rows.skip i := by
    apply Delta.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  exact congrArg (fun b : Delta 1 2 => X.res (MG.op b) (Delta.ident 0) z) r

theorem small_id (y : Object X) :
    (Edge.id (actual y)).edge = X.res (MG.op (Delta.drop 1)) (Delta.ident 0) y :=
  congrArg (fun b : Delta 1 0 => X.res (MG.op b) (Delta.ident 0) y)
    (Delta.to_zero (delta (SimplexCategory.σ (0 : Fin 1))))

theorem path_eq (d : Fibrant X) (v : (fixedHom X x y).pt () 1) :
    homMk (asEdge (x := x) (y := y) (atVertex (fixedHom X x y) 0 v)) =
    homMk (asEdge (x := x) (y := y) (atVertex (fixedHom X x y) 1 v)) := by
  obtain ⟨z,p,q,r⟩ := MG.RelativePath.triangle (a := endsOf x y) d v
  let s : Edge.CompStruct
      (asEdge (x := x) (y := y) (atVertex (fixedHom X x y) 0 v)) (Edge.id (actual y))
      (asEdge (x := x) (y := y) (atVertex (fixedHom X x y) 1 v)) :=
    Edge.CompStruct.mk z ((small_face (X := X) 2 z).trans p)
      ((small_face (X := X) 0 z).trans (r.trans (small_id y).symm))
      ((small_face (X := X) 1 z).trans q)
  have t := HomotopyCategory.homMk_comp_homMk s
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at t

abbrev rawObject (x : Object X) := HomotopyCategory.mk (actual x)

def descend (d : Fibrant X) (x y : Object X) :
    One.Fibre (endsOf x y) → (rawObject x ⟶ rawObject y) :=
  Quotient.lift (fun v => homMk (asEdge (x := x) (y := y) v)) (by
    intro v w e
    change WeakUnits.Components.Path _ v w at e
    induction e with
    | step e =>
      obtain ⟨p,rfl,rfl⟩ := e
      exact path_eq d p
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh => exact ih.trans jh)

theorem descend_map (d : Fibrant X) (p : One.Fibre (endsOf x y)) :
    (mapHomotopyCategory (reduce X)).map (descend d x y p) = homMk (classEdge x y p) := by
  refine Quotient.inductionOn p ?_
  intro v
  exact (SSet.mapHomotopyCategory_map_homMk (reduce X) (asEdge (x := x) (y := y) v)).trans
    (congrArg homMk (reduce_asEdge _))

end Ho
end
end WeakUnits.Geometry.Bisimplicial
