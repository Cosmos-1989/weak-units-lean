module
public import Geometry.IteratedTuplePullback

@[expose] public section

/-! # The recursive hom map is the unique map of fibres induced by the degree-one arrow -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
def pairAt (X : L.Stage) (x y : L.ordinary X) : Fin 2 → L.ordinary X :=
  fun i => ⟨pair (expand (L.encode.obj X).obj) x.val y.val i⟩

def includeHom (X : L.Stage) (x y : L.ordinary X) :
    L.hom X x y ⟶ X.obj.obj (op ⦋1⦌) :=
  L.entry X 1 (L.pairAt X x y)

theorem hom_pullback (X : L.Stage) (x y : L.ordinary X) :
    IsPullback (L.includeHom X x y) (L.exit X 1 (L.pairAt X x y))
      (L.endpoints X 1) (L.named X 1 (L.pairAt X x y)) :=
  L.tuple_pullback X 1 (L.pairAt X x y)

variable (f : X ⟶ Y) (x y : L.ordinary X)

private theorem combine {C : Type 1} [Category.{0} C] {A B T U T' U' : C}
    {p : A ⟶ B} {a : A ⟶ T} {b : B ⟶ U} {m : T ⟶ U}
    {v : T ⟶ T'} {w : U ⟶ U'} {r : T' ⟶ U'}
    (k : p ≫ b = a ≫ m) (e : m ≫ w = v ≫ r) :
    p ≫ b ≫ w = (a ≫ v) ≫ r := by
  rw [← Category.assoc,k,Category.assoc,e,Category.assoc]

theorem hom_square :
    L.homMap f x y ≫ L.includeHom Y ((L.truncation f).obj x) ((L.truncation f).obj y) =
      L.includeHom X x y ≫ f.hom.app (op ⦋1⦌) := by
  have h := congrArg L.view.strictInv.map (OrdinaryShadow.onHom_fst (L.encode.map f) x y)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact combine h (L.row_square f 1)

theorem hom_unique {u : L.hom X x y ⟶
    L.hom Y ((L.truncation f).obj x) ((L.truncation f).obj y)}
    (p : u ≫ L.includeHom Y ((L.truncation f).obj x) ((L.truncation f).obj y) =
        L.includeHom X x y ≫ f.hom.app (op ⦋1⦌)) :
    u = L.homMap f x y :=
  (L.hom_pullback Y _ _).hom_ext (p.trans (L.hom_square f x y).symm)
    (L.terminal.hom_ext _ _)

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
