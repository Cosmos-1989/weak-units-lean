module
public import WeakUnits.ReassembledUnits

@[expose] public section

/-! # Every strictly enriched category is isomorphic to the extraction of its assembly -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
variable (C : Category n) {M : Model n} {t : (theta n).Obj}
theorem back_mult {x y z : C.O} (p : Arrow M (C.hom x y)) (q : Arrow M (C.hom y z)) :
    ((pair p q).seq (C.op.mul x y z)).seq (back C x z) =
      (pair (p.seq (back C x y)) (q.seq (back C y z))).seq ((again C).op.mul x y z) := by
  have h := forward_mult C (x := x) (y := y) (z := z)
    (p.seq (back C x y)) (q.seq (back C y z))
  rw [assoc p,assoc q,back_forward,back_forward,right_id,right_id] at h
  rw [← h,assoc,forward_back,right_id]

def toInput : Functor (again C) C where
  obj x := x
  arr := forward C
  mult := forward_mult C
  unit x p := (forward_weak C x p).mp

def fromInput : Functor C (again C) where
  obj x := x
  arr := back C
  mult := back_mult C
  unit x p := (back_weak C x p).mp

theorem from_to : (fromInput C).seq (toInput C) = Functor.id C :=
  Functor.same rfl (fun x y => heq_of_eq (back_forward C x y))

theorem to_from : (toInput C).seq (fromInput C) = Functor.id (again C) :=
  Functor.same rfl (fun x y => heq_of_eq (forward_back C x y))

def iso : Ordinary.Iso (relative n).toCategory C (again C) where
  to := fromInput C
  inv := toInput C
  unit := from_to C
  counit := to_from C

theorem equivalence (n : Nat) : Ordinary.Equivalence (Extraction.functor n).toFun := by
  refine ⟨?_,fun C => ⟨built C,⟨iso C⟩⟩⟩
  intro X Y
  refine ⟨?_,fun F => ⟨_,Extraction.on_revert (X := X) (Y := Y) F⟩⟩
  intro p q e
  exact (Extraction.revert_on p).symm.trans
    ((congrArg (Extraction.revertMap (X := X) (Y := Y)) e).trans (Extraction.revert_on q))

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
