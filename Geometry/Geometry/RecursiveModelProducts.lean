module
public import Geometry.NestedSegalPullbacks
public import WeakUnits.TamSmallProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section

/-! # Small products and a terminal object among recursive models -/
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

section
variable {I : Type} (X : I → Models n)

def family (X : I → Models n) : Models n :=
  ⟨atZero (Tamsamani.product fun i => expand (X i).obj),
   admissible_zero ((tuples_iff _).mpr
    (SmallProducts.closed (A := fun i => expand (X i).obj)
      (fun i => (tuples_iff _).mp (X i).property)))⟩

def evaluation (i : I) : family X ⟶ X i :=
  homMk (onZero (Tamsamani.proj (fun j => expand (X j).obj) i))

def collect {Y : Models n} (u : ∀ i, Y ⟶ X i) : Y ⟶ family X :=
  homMk {
    app p := ↾fun x i => (u i).hom.app p x
    naturality := by
      intro p q f
      apply ConcreteCategory.hom_ext
      intro x
      exact funext fun i => ConcreteCategory.congr_hom ((u i).hom.naturality f) x }

theorem unique {Y : Models n} (u v : Y ⟶ family X)
    (w : ∀ i, u ≫ evaluation X i = v ≫ evaluation X i) : u = v := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro x
  exact funext fun i => ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun z => z.hom) (w i)) p) x

def fanLimit : IsLimit (Fan.mk (family X) (evaluation X)) :=
  Fan.IsLimit.mk _ (fun s => collect X s.proj) (fun _ _ => rfl)
    (fun _ _ a => unique X _ _ a)

end

def star (n : ℕ) : Models n := family (n := n) (I := Fin 0) Fin.elim0

def erase (Y : Models n) : Y ⟶ star n := collect _ (fun i => Fin.elim0 i)

def terminal (n : ℕ) : IsTerminal (star n) :=
  IsTerminal.ofUniqueHom erase (fun _ f => unique _ f _ (fun i => Fin.elim0 i))

end Ends
end
end WeakUnits.Geometry.Multi.Iteration
