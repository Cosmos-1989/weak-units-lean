module
public import WeakUnits.EnrichedUnitClasses
public import WeakUnits.EnrichedTruncation

@[expose] public section

/-! # The ordinary truncation in Definition 7.1 is a category of components of realized input homs -/
namespace WeakUnits.Cells.Native.Enrichment.Actions
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
open Selection (on_point)
variable {A B C : Category n} {x y z : A.O}
def identity (A : Category n) (x : A.O) : Class (A.hom x x) := rep (A.units x).choose

theorem is_identity (p : Vertex (A.hom x x)) : rep p = identity A x ↔ Weak A.op p :=
  (unit_iff A.op (A.units x).choose_spec).symm

def truncation (A : Category n) : Ordinary.Category.{0,0} where
  Obj := A.O
  Hom x y := Class (A.hom x y)
  one := identity A
  mul := mult A.op
  left := fun {x _} b => left_id A.op (A.units x).choose_spec b
  right := fun {_ y} b => right_id A.op (A.units y).choose_spec b
  assoc := assoc A.op

theorem iso_iff (A : Category n) (x y : A.O) :
    Nonempty (Ordinary.Iso (truncation A) x y) ↔ Extraction.Isomorphic A.op x y := by
  constructor
  · rintro ⟨⟨a,b,l,r⟩⟩
    obtain ⟨p,rfl⟩ := onto (A.hom x y) a
    obtain ⟨q,rfl⟩ := onto (A.hom y x) b
    exact ⟨p,q,(is_identity (A := A) (x := x) _).mp ((mult_rep A.op p q).symm.trans l),
      (is_identity (A := A) (x := y) _).mp ((mult_rep A.op q p).symm.trans r)⟩
  rintro ⟨p,q,l,r⟩
  exact ⟨⟨rep p,rep q,
    (mult_rep A.op p q).trans ((is_identity (A := A) (x := x) _).mpr l),
    (mult_rep A.op q p).trans ((is_identity (A := A) (x := y) _).mpr r)⟩⟩

end
end WeakUnits.Cells.Native.Enrichment.Actions
