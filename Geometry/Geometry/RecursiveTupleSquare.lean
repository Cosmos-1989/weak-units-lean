module
public import Geometry.RecursiveModelProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

@[expose] public section

/-! # Endpoint and point maps into powers of the object diagram -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace Ends
open Spine
variable (h : Inner A) (t : Tuple (expand A) m)

abbrev row (h : Inner A) (m : ℕ) := (nested h).obj (op ⦋m⦌)
abbrev constant (h : Inner A) (m : ℕ) := fun _ : Fin (m+1) => row h 0

def endpoints (h : Inner A) (m : ℕ) : row h m ⟶ family (constant h m) :=
  collect _ (fun i => (nested h).map (Large.simplex (Delta.point i)).op)

/-- The global element associated to a vertex. -/
def point (h : Inner A) (x : vertices (Z A)) : star n ⟶ row h 0 :=
  homMk ((show (star n).obj ⟶ (Functor.const (Axis n)ᵒᵖ).obj (vertices (Z A)) from
    { app _ := ↾fun _ => x, naturality _ _ _ := rfl }) ≫ collapse (Z A))

def named (h : Inner A) (t : Tuple (expand A) m) : star n ⟶ family (constant h m) :=
  collect _ (fun i => point h (t i))

def piece (h : Inner A) (t : Tuple (expand A) m) : Models n :=
  ⟨atZero (fibre (expand A) t),admissible_zero ((tuples_iff _).mpr (h.atTuple t))⟩

def includePiece (h : Inner A) (t : Tuple (expand A) m) : piece h t ⟶ row h m :=
  homMk { app _ := ↾fun x => x.val, naturality _ _ _ := rfl }

theorem square :
    includePiece h t ≫ endpoints h m = erase (piece h t) ≫ named h t := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro x
  exact funext x.property

end Ends
end
end WeakUnits.Geometry.Multi.Iteration
