module
public import WeakUnits.SuccessiveClasses

@[expose] public section

/-! # The ordinary truncation computed by the successive realization -/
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
theorem left_id {p : Vertex (H x x)} (u : Weak D p) (b : Class P (H x y)) :
    mult h D (rep P p) b = b := by
  obtain ⟨v,rfl⟩ := (bijective P _).2 b
  exact (change_mult h D (Actions.rep p) v).symm.trans
    (congrArg (change P (H x y)) (Actions.left_id D u v))

theorem right_id {p : Vertex (H x x)} (u : Weak D p) (b : Class P (H y x)) :
    mult h D b (rep P p) = b := by
  obtain ⟨v,rfl⟩ := (bijective P _).2 b
  exact (change_mult h D v (Actions.rep p)).symm.trans
    (congrArg (change P (H y x)) (Actions.right_id D u v))

theorem mult_assoc (p : Class P (H x y)) (q : Class P (H y z)) (r : Class P (H z w)) :
    mult h D (mult h D p q) r = mult h D p (mult h D q r) := by
  obtain ⟨a,rfl⟩ := onto P _ p
  obtain ⟨b,rfl⟩ := onto P _ q
  obtain ⟨c,rfl⟩ := onto P _ r
  simp only [mult_rep,Enrichment.associative]

def truncation (A : Category n) : Ordinary.Category.{0,0} where
  Obj := A.O
  Hom x y := Class P (A.hom x y)
  one x := rep P (A.units x).choose
  mul := mult h A.op
  left := fun {x _} b => left_id h A.op (A.units x).choose_spec b
  right := fun {_ y} b => right_id h A.op (A.units y).choose_spec b
  assoc := mult_assoc h A.op

def changeFunctor (A : Category n) : Ordinary.Fun (Actions.truncation A) (truncation h A) where
  obj x := x
  map {x y} := change P (A.hom x y)
  one _ := rfl
  mul := change_mult h A.op

theorem equivalence (A : Category n) : Ordinary.Equivalence (changeFunctor h A) :=
  ⟨fun x y => bijective P (A.hom x y),fun x => ⟨x,⟨.refl x⟩⟩⟩

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
