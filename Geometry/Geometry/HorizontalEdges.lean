module
public import Geometry.EdgesOfClasses
public import Geometry.UnderlyingQuasicategory
public import WeakUnits.FixedPathFaces

@[expose] public section

/-! # The horizontal map to fibre components and its action on individual edges -/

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

theorem good (x : X.pt (key n) 0) : Good X x := by
  intro p k a b e s t
  have ha : a = b := Prod.ext e.1 rfl
  rw [ha, Delta.to_zero s, Delta.to_zero t]

def reduce (X : Space.{1} 1) : horizontal X ⟶ classes X where
  app p := ↾fun v => cls (H X) (p := key p.unop.len) ⟨v,good (X := X) v⟩
  naturality p q b := by apply ConcreteCategory.hom_ext; intro; rfl

theorem reduce_natural (f : Tamsamani.Hom X Y) :
    horizontalMap f ≫ reduce Y = reduce X ≫ onClasses f := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro v
  rfl

abbrev actual (x : Object X) : (horizontal X) _⦋0⦌ := x

theorem reduce_actual (x : Object X) : (reduce X).app _ (actual x) = point x := rfl

abbrev reps (x y : Object X) := (fixedHom X x y).pt () 0

theorem at_end (v : reps x y) (i : Fin 2) :
    X.res (MG.op (Delta.point i)) (Delta.ident 0) v.val = endsOf x y i := by
  refine (v.property i).trans ?_
  have h : Delta.drop 0 = Delta.ident 0 := (Delta.to_zero _).symm
  rw [h]
  exact X.ident _

def asEdge (v : reps x y) : (horizontal X).Edge (actual x) (actual y) :=
  Edge.mk v.val (by
    change (horizontal X).map (SimplexCategory.δ 1).op v.val = _
    rw [SimplexCategory.δ_one_eq_const]
    exact at_end v 0) (by
    change (horizontal X).map (SimplexCategory.δ 0).op v.val = _
    rw [SimplexCategory.δ_zero_eq_const]
    exact at_end v 1)

theorem asEdge_bijective (x y : Object X) : Function.Bijective (@asEdge X x y) := by
  refine ⟨fun v w e => Subtype.ext (congrArg Edge.edge e),?_⟩
  intro e
  have h : Tamsamani.Over (n := 0) X (p := ()) (k := 0) (endsOf x y) e.edge := by
    intro i
    have r : X.res (join (n := 0) (p := ()) (q := ()) (Delta.ident 0) ()) (Delta.drop 0) (endsOf x y i) = endsOf x y i := by
      rw [show Delta.drop 0 = Delta.ident 0 from (Delta.to_zero _).symm]
      exact X.ident _
    refine Eq.trans ?_ r.symm
    fin_cases i
    · have p := e.src_eq
      change (horizontal X).map (SimplexCategory.δ 1).op e.edge = _ at p
      rw [SimplexCategory.δ_one_eq_const] at p
      exact p
    have p := e.tgt_eq
    change (horizontal X).map (SimplexCategory.δ 0).op e.edge = _ at p
    rw [SimplexCategory.δ_zero_eq_const] at p
    exact p
  exact ⟨⟨e.edge,h⟩, Edge.ext rfl⟩

theorem reduce_asEdge (v : reps x y) :
    (asEdge v).map (reduce X) =
      classEdge x y (cls (n := 0) (fixedHom X x y) (p := ()) v) :=
  Edge.ext rfl

end Ho
end
end WeakUnits.Geometry.Bisimplicial
