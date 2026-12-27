module
public import Geometry.MarkedDiagonal

@[expose] public section

/-! # Maps into the bisimplicial nerve classify maps inverting the marked diagonal edges -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{u} 1} {X Y Z : SSet.{max 1 u}}

def restrictGrid (f : diag A ⟶ X) (h : Respects f) (x : A.pt (m,()) n) :
    Grid X m n where
  app {k} a b := f.app (op ⦋k⦌) ⟨A.res (hor a) b x⟩
  nat {k l} d a b := by
    erw [← cut_map f d]
    exact congrArg (f.app _) (ULift.ext (A.comp (hor d) (hor a) d b x))
  inv i b := by
    have e := h (A.res (hor (Delta.point i)) b x)
    unfold vertical at e
    erw [A.comp (hor (Delta.drop 1)) (hor (Delta.point i)) (Delta.ident 1) b] at e
    exact e

def write (f : diag A ⟶ X) (h : Respects f) : Hom A (nerve X) where
  app x := restrictGrid f h x
  nat {p q k l} d t x := by
    apply Grid.ext
    intro r a b
    exact congrArg (f.app _) (ULift.ext (A.comp (hor a) d b t x))

theorem read_write (f : diag A ⟶ X) (h : Respects f) : read (write f h) = f := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  exact congrArg (f.app n) (ULift.ext (A.ident z.down))

theorem grid_value (f : Hom A (nerve X)) (x : A.pt (m,()) n)
    (a : Delta k m) (b : Delta k n) :
    (read f).app (op ⦋k⦌) (ULift.up (A.res (hor a) b x)) = (f.app x).app a b :=
  congrArg (fun t : Grid X k k => t.app (Delta.ident k) (Delta.ident k)) (f.nat (hor a) b x)

theorem write_read (f : Hom A (nerve X)) : write (read f) (read_respects f) = f :=
  Hom.ext fun x => Grid.ext fun a b => grid_value f x a b

theorem read_injective {f g : Hom A (nerve X)} (e : read f = read g) : f = g := by
  apply Hom.ext
  intro p k x
  apply Grid.ext
  intro r a b
  let z : (diag A) _⦋r⦌ := ⟨A.res (hor a) b x⟩
  exact (grid_value f x a b).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋r⦌)) z).trans (grid_value g x a b))

def adjunction (A : Space.{u} 1) (X : SSet.{max 1 u}) :
    Hom A (nerve X) ≃ { f : diag A ⟶ X // Respects f } where
  toFun f := ⟨read f,read_respects f⟩
  invFun f := write f.val f.property
  left_inv := write_read
  right_inv f := Subtype.ext (read_write f.val f.property)

end
end WeakUnits.Geometry.Rectangular
