module
public import WeakUnits.EnrichedOrdinaryCategory

@[expose] public section

/-! # The truncation of an enriched functor and its test for essential surjectivity -/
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
variable (F : Functor A B)

def map (a : Class (A.hom x y)) : Class (B.hom (F.obj x) (F.obj y)) :=
  ((F.arr x y).send.val (theta n).pt).components a

theorem map_rep (p : Vertex (A.hom x y)) :
    map F (rep p) = rep (app (F.arr x y) p) :=
  congrArg (obj (B.hom (F.obj x) (F.obj y))).cls (on_point (F.arr x y) p)

theorem map_identity (x : A.O) : map F (identity A x) = identity B (F.obj x) :=
  (map_rep F (A.units x).choose).trans ((is_identity (A := B) (x := F.obj x) _).mpr
    (F.unit _ _ (A.units x).choose_spec))

theorem map_mult (p : Class (A.hom x y)) (q : Class (A.hom y z)) :
    map F (mult A.op p q) = mult B.op (map F p) (map F q) := by
  obtain ⟨s,rfl⟩ := onto _ p
  obtain ⟨t,rfl⟩ := onto _ q
  rw [mult_rep,map_rep,map_rep,map_rep,mult_rep,Reconstruction.on_products]

def onCategory : Ordinary.Fun (truncation A) (truncation B) where
  obj := F.obj
  map := map F
  one := map_identity F
  mul := map_mult F

theorem dk : F.DK ↔
    (∀ y, ∃ x, Nonempty (Ordinary.Iso (truncation B) ((onCategory F).obj x) y)) ∧
      ∀ x y, Pointwise (F.arr x y).send := by
  exact and_congr (forall_congr' fun y => exists_congr fun x => (iso_iff B (F.obj x) y).symm)
    (forall_congr' fun x => forall_congr' fun y => (F.arr x y).criterion.symm)

end
end WeakUnits.Cells.Native.Enrichment.Actions
