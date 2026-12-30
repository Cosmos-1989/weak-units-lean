module
public import WeakUnits.EnrichedRealVertices
public import WeakUnits.RealizedClassProducts

@[expose] public section

/-! # Arrows and composition of the ordinary truncation use the components of the given hom objects -/
namespace WeakUnits.Cells.Native.Enrichment.Actions
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
open Selection (on_point)
abbrev Class (M : Model n) := (obj M).components

def rep (p : Vertex X) : Class X := (obj X).cls (point p)

theorem onto (X : Model n) : Function.Surjective (rep (X := X)) := by
  intro u
  exact Quotient.inductionOn u (fun v => Labels.covers_point X.val.marks .unit v)

def mult (p : Class (H x y)) (q : Class (H y z)) : Class (H x z) :=
  Coherent.Classes.operation ((multiply D x y z).val (theta n).pt) p q

theorem mult_rep (p : Vertex (H x y)) (q : Vertex (H y z)) :
    mult D (rep p) (rep q) = rep (times D p q) :=
  compose_points D p q

theorem assoc (p : Class (H x y)) (q : Class (H y z)) (r : Class (H z w)) :
    mult D (mult D p q) r = mult D p (mult D q r) := by
  obtain ⟨a,rfl⟩ := onto _ p
  obtain ⟨b,rfl⟩ := onto _ q
  obtain ⟨c,rfl⟩ := onto _ r
  simp only [mult_rep,Enrichment.associative]

theorem fixed_at {C : Theta.Cat} {M N : Pre C} (x : (M.obj C.pt).obj 0) (t : (N.obj C.pt).obj 0) :
    ((RealizedProduct.fixed N x).val C.pt).app t = x :=
  ((M.obj C.pt).constant_zero _).trans
    ((congrArg (fun f => (M.act f).app x) (C.unique (C.unit _)).symm).trans (M.ident _))

end
end WeakUnits.Cells.Native.Enrichment.Actions
