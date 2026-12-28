module
public import WeakUnits.CanonicalGlobeLabels

@[expose] public section

/-! # Strict naturality of the globular labels in dimensions zero through four -/

namespace WeakUnits.Theta.Direct
open Site Positive Cells.Algebraic
open Ordinary (RelFun)
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Labels (FamilyOf Correct ClassOf Related point atObj down)
open Labels.Joint (individual)
open Realization (insert realize Pointwise)
namespace GlobeLabels
open FourNerve
variable {U V : Four.{0}}

/-- The square on the original name is strictly commutative, including
for names lying over specified, possibly non-discrete boundaries. -/
theorem natural {p : StrictMap U V} (e : StrictMap.Unital p) (t : (theta 4).Obj)
    (x : ((nerve U).obj t).obj 0) {y : ((nerve V).obj t).obj 0}
    (h : ((onNerve p).val t).app x = y) :
    ((action e).val t).app (((insert (marks U)).val t).app x) =
      ((insert (marks V)).val t).app y := by
  subst y
  exact congrArg (fun r : Mor (nerve U) (restrict (site 4) (real V)) =>
    (r.val t).app (m := 0) x) (Realization.natural (marked e))

theorem on_objects {p : StrictMap U V} (u : Intrinsic U) (v : Intrinsic V)
    (e : StrictMap.Unital p) (x : U.O) :
    ((action e).val (theta 4).pt).app ((canonical u).l₀ .unit x) =
      (canonical v).l₀ .unit (p.obj x) :=
  natural e (theta 4).pt (String.point (first U) (a := PUnit.unit) x)
    (String.point_map (onFirst p) (a := PUnit.unit) x)

theorem on_one {p : StrictMap U V} (u : Intrinsic U) (v : Intrinsic V)
    (e : StrictMap.Unital p) {b} (x : U.one.X b) :
    ((action e).val ((Disks.globes 4).upper (0 : Fin 4))).app ((canonical u).l₁ b x).val =
      ((canonical v).l₁ _ (p.one.val b x)).val :=
  natural e _ (j₁ U x) (disk₁ p x)

theorem on_two {p : StrictMap U V} (u : Intrinsic U) (v : Intrinsic V)
    (e : StrictMap.Unital p) {b} (x : U.two.X b) :
    ((action e).val ((Disks.globes 4).upper (1 : Fin 4))).app ((canonical u).l₂ b x).val.val =
      ((canonical v).l₂ _ (p.two.val b x)).val.val :=
  natural e _ (j₂ U x) (disk₂ p x)

theorem on_three {p : StrictMap U V} (u : Intrinsic U) (v : Intrinsic V)
    (e : StrictMap.Unital p) {b} (x : U.three.X b) :
    ((action e).val ((Disks.globes 4).upper (2 : Fin 4))).app ((canonical u).l₃ b x).val.val.val =
      ((canonical v).l₃ _ (p.three.val b x)).val.val.val :=
  natural e _ (j₃ U x) (disk₃ p x)

theorem on_four {p : StrictMap U V} (u : Intrinsic U) (v : Intrinsic V)
    (e : StrictMap.Unital p) {b} (x : U.four.X b) :
    ((action e).val ((Disks.globes 4).upper (3 : Fin 4))).app ((canonical u).l₄ b x).val.val.val.val =
      ((canonical v).l₄ _ (p.four.val b x)).val.val.val.val :=
  natural e _ (j₄ U x) (disk₄ p x)

end GlobeLabels
end
end WeakUnits.Theta.Direct
