module
public import WeakUnits.TransferCore
public import WeakUnits.BinaryCore
public import WeakUnits.CompleteRows

@[expose] public section

/-! # Replacing the pure positive restriction of a Segal space -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Augmented
variable {X : Pre (theta n)} {Y : Pre (siteCat n)}

abbrev restrictPure (X : Pre (theta n)) : Pre (siteCat n) := cut (region n) X

theorem segal_of_equivalence (h : SegalFibrant (Support.thetaSystem n) X)
    (k : InjectiveFibrant Y) (u : Transform (restrictPure X) Y)
    (e : ∀ t, HEquiv (u.val (coord (region n) t))) :
    SegalFibrant (PureSite.system n) Y :=
  transfer (closed n) (Disks.point n) (pure_globe n) h k u e

abbrev model (X : Pre (theta n)) : Pre (siteCat n) := Row.fibrantModel (restrictPure X)

theorem model_segal (h : SegalFibrant (Support.thetaSystem n) X) :
    SegalFibrant (PureSite.system n) (model X) := by
  refine segal_of_equivalence h ?_ (Row.replace (restrictPure X)) (fun _ => Row.replace_equiv _ _)
  apply Entire.to_full
  apply Ran.replaced
  intro t
  cases t with
  | none => exact Pasting.discrete_kan Empty
  | some t => exact Site.object_kan h.injective t.val

/-- The comparison is tested on a replacement of the actual restriction.
Completeness and top truncation are not needed for the lifting. -/
theorem core_for_replacement (h : Outer.CompleteSegal X) (i : Fin n) :
    TrivialFibration (restrictMap (model X) (top (union (Binary.pos i)))) :=
  Binary.core_extension i (model_segal h.fibrant)


end
end WeakUnits.Theta.Positive.PureSite
