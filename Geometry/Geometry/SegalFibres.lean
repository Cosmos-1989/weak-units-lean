module
public import Geometry.ClassifyingPresentation
public import Geometry.LargeHomotopies
public import Geometry.DiagramComponents
public import WeakUnits.MappingComparisons

@[expose] public section

/-! # Strict fibres of the vertex maps in a Mathlib simplicial space -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan (Fibrant Invertible)
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace SegalFibre
variable {m n k : ℕ} {X Y Z : Space.{1} 1} {K : SSet.{1}}

abbrev row (X : Space.{1} 1) (m : ℕ) := (write X).obj (op ⦋m⦌)

def atIndex (X : Space.{1} 1) (i : Fin (m+1)) : row X m ⟶ row X 0 :=
  (write X).map (Large.simplex (Delta.point i)).op

def fixed (X : Space.{1} 1) (a : Tuple X m) : (row X m).Subcomplex where
  obj j := {t | Tamsamani.Over (n := 0) X a (p := ()) (k := j.unop.len) t}
  map f _ h := Tamsamani.Over.res h () (Large.delta f.unop)

theorem membership (a : Tuple X m) (j : SimplexCategoryᵒᵖ) (t : (row X m).obj j) :
    t ∈ (fixed X a).obj j ↔
    ∀ i, (atIndex X i).app j t = (SSet.const (X := row X m) (Y := row X 0) (a i)).app j t :=
  Iff.rfl

abbrev strings (X : Space.{1} 1) (a : Tuple X m) : SSet.{1} := (fixed X a : SSet)

def push (f : Tamsamani.Hom X Y) (a : Tuple X m) :
    strings X a ⟶ strings Y (fun i => f.app (a i)) := Large.induced (fibreNat f a)

theorem push_commutes (f : Tamsamani.Hom X Y) (a : Tuple X m) :
    push f a ≫ (fixed Y (fun i => f.app (a i))).ι =
      (fixed X a).ι ≫ (induced f).app (op ⦋m⦌) := rfl

theorem kan (h : Fibrant X) (a : Tuple X m) : SSet.KanComplex (strings X a) :=
  Large.kan (TupleFrame.fibrant_tuple h a)

theorem equivalent {g : Tamsamani.Hom X Y} (d : MG.DK g) (a : Tuple X m) :
    Large.IsHomotopyEquivalence (push g a) :=
  Large.homotopy_equivalence.mp (d.strings a)

end SegalFibre
end
end WeakUnits.Geometry.Bisimplicial
