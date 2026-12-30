module
public import WeakUnits.EnrichmentComposition
public import WeakUnits.MarkedCompositionClass
public import WeakUnits.TranslationTargetEquivalence

@[expose] public section

/-! # Realizing multiplication on a product by a marked two-column diagram -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
open Disks (globes)
open Labels.Arrays (Closed table)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test)
open Tower.Tensor.Coherent (duplicate combine)
abbrev spanTable := table (Nat.zero_lt_succ n) (closed D PUnit.unit)
abbrev spanMark (x y z : O) := Decoding.weakUnits (binary (H x y) (H y z))

def legOne (x y z : O) : Marking.Hom (spanMark (H := H) x y z) (markedAt D x y) :=
  (Decoding.marked (first _ _)).seq (fromHom D x y)

def legTwo (x y z : O) : Marking.Hom (spanMark (H := H) x y z) (markedAt D y z) :=
  (Decoding.marked (second _ _)).seq (fromHom D y z)

def liftSpan (x y z : O) :=
  Selector.liftPair (A := (baseModel D).marks) (q := Labels.Arrays.pairAt (front O n) PUnit.unit)
    x y z (legOne D x y z) (legTwo D x y z)

def bridge (x y z : O) :=
  (send (duplicate (spanMark (H := H) x y z))).thenMap (send (liftSpan D x y z))

theorem combined (x y z : O) :
    combine (i := x) (j := y) (k := z) (closed D PUnit.unit)
      (legOne D x y z) (legTwo D x y z) =
    (Decoding.marked (D.mul x y z)).seq (fromHom D x z) := by
  apply Marking.Hom.ext
  refine Mor.ext fun t _ v => ?_
  have e := Labels.Arrays.strict_value (t := t) (x := x) (y := y) (z := z)
    (closed D PUnit.unit) (legOne D x y z) (legTwo D x y z) v v
  refine e.trans ?_
  change ((baseModel D).system.atShape t).op (axis (n := n) x y z)
    (read D (app (first (H x y) (H y z)) v)) (read D (app (second (H x y) (H y z)) v)) =
      read D (app (D.mul x y z) v)
  refine (read_value D _).symm.trans ?_
  rw [product,value_read,value_read]
  unfold times
  exact congrArg (fun a => read D (app (D.mul x y z) (t := t) a))
    (eta (t := t) (X := H x y) (Y := H y z) v)

end
end WeakUnits.Cells.Native.Enrichment
