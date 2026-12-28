module
public import WeakUnits.MultiplicationNerve
public import WeakUnits.ProductNerveIso
public import WeakUnits.NativeSelectorProduct

@[expose] public section

/-! # The strict composition functor and the inner closure hypothesis of Definition 7.1 -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

abbrev homs (x y : A.X a) := Slice.atWall A.next (bd x y)

theorem law (h : d < w) (x y z : A.X a) :
    Operation ⟨d,h⟩ (homs x y) (homs y z) (homs x z) :=
  ⟨fun _ => high h x y z,fun v => False.elim v⟩

def comp (h : d < w) (U : Tower w A.next n) (x y z : A.X a) :
    Strict (homs x z) (product (homs x y) (homs y z) U U).obj U :=
  binary (law h x y z) U

theorem closed_iff (r : U.Recursive) :
    Closed h U.marks a ↔ ∀ x y z : A.X a, (comp h U x y z).Marked := by
  rw [closedAt_iff a r]
  constructor
  · intro b x y z
    exact (binary_iff (o := law h x y z) r).mpr (fun _ => b x y z)
  intro k x y z
  exact (binary_iff (o := law h x y z) r).mp (k x y z) ()

theorem inner_iff (r : U.Recursive) :
    Closed h U.marks a ↔ ∀ x y z : A.X a, (comp h U x y z).preservesCells := by
  rw [closed_iff r]
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
    Strict.marked_cells (recursive (homs x y) (homs y z) r r) r _

theorem comp_value (h : d < w) (x y z : A.X a) (t : (theta n).Obj)
    (s : ((product (homs x y) (homs y z) U U).obj.system.atShape t).X ()) :
    ((comp h U x y z).onNerve.atShape t).val () s =
      (U.system.atShape t).op (high h x y z) (project (homs x y) (homs y z) U U t () s).1
        (project (homs x y) (homs y z) U U t () s).2 :=
  (law h x y z).coordinates _ _ t () s

theorem comp_pair (r : U.Recursive) (c : Closed h U.marks a) (x y z : A.X a) :
    Labels.arrowAt ((closed_iff r).mp c x y z) () =
      (nervePair (homs x y) (homs y z) r r ()).seq
        (Selector.compose (table h c) x y z (Marking.Hom.unit _) (Marking.Hom.unit _)) := by
  apply Marking.Hom.ext
  refine Mor.ext fun t m s => ?_
  refine (comp_value (U := U) h x y z t s).trans ?_
  exact (strict_value (t := t) (x := x) (y := y) (z := z) c (Marking.Hom.unit _)
    (Marking.Hom.unit _) _ _).symm

end
end WeakUnits.Cells.Native.Tower.Tensor
