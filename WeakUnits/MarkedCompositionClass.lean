module
public import WeakUnits.CompositionAlignment

@[expose] public section

/-! # Evaluating a natural multiplication on two marked maps with common source -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}

open Selector (first second liftPair)

def duplicate (M : Marking (globes n) P) :
    Marking.Hom M (Assembly.pairMarks M M) :=
  ⟨(Marking.Hom.unit M).map.pair (Marking.Hom.unit M).map,fun _ _ e => ⟨e,e⟩⟩

variable {i j k l : A.X a}
    (f : Marking.Hom M (U.marks (bd i j))) (g : Marking.Hom M (U.marks (bd j k)))

def combine (c : Closed h U.marks a) (f : Marking.Hom M (U.marks (bd i j)))
    (g : Marking.Hom M (U.marks (bd j k))) : Marking.Hom M (U.marks (bd i k)) :=
  (duplicate M).seq (Selector.compose (table h c) i j k f g)

theorem computes :
    Same (((send f).pair (send g)).thenMap (multiply D i j k)) (send (combine (closed r D) f g)) := by
  let T := table h (closed r D)
  let L := liftPair (A := U.marks) (q := pairAt A a) i j k f g
  let v := send (duplicate M)
  have a₁ : v.thenMap ((send L).thenMap (T.fst i j k)) = send f := by
    rw [Selector.lift_fst]
    exact (congrArg (fun a => a.thenMap (send f))
      ((Realization.send_comp (duplicate M) (Selector.first M M)).symm.trans
        (Realization.send_unit M)))
  have a₂ : v.thenMap ((send L).thenMap (T.snd i j k)) = send g := by
    rw [Selector.lift_snd]
    exact (congrArg (fun a => a.thenMap (send g))
      ((Realization.send_comp (duplicate M) (Selector.second M M)).symm.trans
        (Realization.send_unit M)))
  have a₃ : v.thenMap ((send L).thenMap (T.out i j k)) = send (combine (closed r D) f g) := by
    rw [Selector.lift_out]
    exact (Realization.send_comp _ _).symm
  rw [← a₁,← a₂,← a₃]
  exact Same.pre (Same.pre (triangle_class D r i j k) (send L)) v

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
