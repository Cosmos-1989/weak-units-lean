module
public import WeakUnits.SuccessiveUnitTest
public import WeakUnits.EnrichedTruncationDK

@[expose] public section

/-! # Composition on the components of the homs after arbitrary successive realizations -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
def change (P : Chosen n) (X : Model n) : Actions.Class X → Class P X :=
  ((P X).compare.val (theta n).pt).components

theorem change_rep (P : Chosen n) (p : Vertex X) :
    change P X (Actions.rep p) = rep P p := rfl

theorem bijective (P : Chosen n) (X : Model n) :
    Function.Injective (change P X) ∧ Function.Surjective (change P X) :=
  Globular.Ground.bijective ((P X).weak (theta n).pt)

theorem onto (P : Chosen n) (X : Model n) : Function.Surjective (rep P (X := X)) := by
  intro v
  obtain ⟨u,rfl⟩ := (bijective P X).2 v
  obtain ⟨p,rfl⟩ := Actions.onto X u
  exact ⟨p,rfl⟩

def mult (p : Class P (H x y)) (q : Class P (H y z)) : Class P (H x z) :=
  Tower.Tensor.Coherent.Classes.operation ((multiply h D x y z).val (theta n).pt) p q

theorem mult_rep (p : Vertex (H x y)) (q : Vertex (H y z)) :
    mult h D (rep P p) (rep P q) = rep P (times D p q) := by
  have d := (Rect.Direct.component
    (p := (Actions.multiply D x y z).thenMap (P (H x z)).compare)
    (q := (together (P (H x y)).compare (P (H y z)).compare).thenMap (multiply h D x y z))
    (intertwines h D x y z) (theta n).pt).vertices (point p,point q)
  exact d.symm.trans (congrArg (change P (H x z)) (Actions.compose_points D p q))

theorem change_mult (p : Actions.Class (H x y)) (q : Actions.Class (H y z)) :
    change P (H x z) (Actions.mult D p q) = mult h D (change P (H x y) p) (change P (H y z) q) := by
  obtain ⟨s,rfl⟩ := Actions.onto _ p
  obtain ⟨t,rfl⟩ := Actions.onto _ q
  rw [Actions.mult_rep,change_rep,change_rep,change_rep,mult_rep]

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
