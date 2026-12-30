module
public import WeakUnits.EnrichmentTriangle

@[expose] public section

/-! # Projection formulas for the triangle induced by two maps with common domain -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
open Disks (globes)
open Labels.Arrays (Closed table)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test)
open Tower.Tensor.Coherent (duplicate combine)
variable {B : Type} {d w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}
    {P : Space (site n)} {R : Marking (globes n) P} {i j k : A.X a}
    (c : Closed h U.marks a)
    (f : Marking.Hom R (U.marks (bd i j))) (g : Marking.Hom R (U.marks (bd j k)))
theorem rearrange {F G L K : Pre (theta n)} (p : Transform F G)
    (q : Transform G L) (r : Transform L K) :
    (p.thenMap q).thenMap r = p.thenMap (q.thenMap r) := rfl

def diagonal :=
  (send (duplicate R)).thenMap (send (Selector.liftPair (A := U.marks)
    (q := Labels.Arrays.pairAt A a) i j k f g))

theorem diag_fst : (diagonal (U := U) (i := i) (j := j) (k := k) f g).thenMap ((table h c).fst i j k) = send f := by
  unfold diagonal
  rw [rearrange,Selector.lift_fst]
  refine (rearrange _ _ _).symm.trans ?_
  exact congrArg (fun a => a.thenMap (send f))
    ((Realization.send_comp (duplicate R) (Selector.first R R)).symm.trans (Realization.send_unit R))

theorem diag_snd : (diagonal (U := U) (i := i) (j := j) (k := k) f g).thenMap ((table h c).snd i j k) = send g := by
  unfold diagonal
  rw [rearrange,Selector.lift_snd]
  refine (rearrange _ _ _).symm.trans ?_
  exact congrArg (fun a => a.thenMap (send g))
    ((Realization.send_comp (duplicate R) (Selector.second R R)).symm.trans (Realization.send_unit R))

theorem diag_out : (diagonal (U := U) (i := i) (j := j) (k := k) f g).thenMap ((table h c).out i j k) =
    send (combine c f g) := by
  unfold diagonal
  rw [rearrange,Selector.lift_out]
  exact (Realization.send_comp _ _).symm

end
end WeakUnits.Cells.Native.Enrichment
