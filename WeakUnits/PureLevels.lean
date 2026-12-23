module
public import WeakUnits.BoundaryTransfer
public import WeakUnits.PurePathCriterion

@[expose] public section

/-! # Fibre truncation in the four pure positive restrictions of a complete target -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Outer (CompleteSegal)
open Outer.UnitPaths.Globe (boundaries HasBound full_bound cutLast first two three four_bound
  first_bound two_bound three_bound segal)
open Pasting.Fillers (Level)

structure Target (d : Nat) (Y : Pre (siteCat n)) : Prop where
  fibrant : SegalFibrant (system n) Y
  cells : boundaries d (system n) Y (peak n)

namespace Target
variable {d : Nat} {X : Pre (theta (n+1))} {Y : Pre (siteCat (n+1))}

theorem restrict (h : SegalFibrant (Support.thetaSystem (n+1)) X) (v : HasBound d X)
    (k : InjectiveFibrant Y) (u : Transform (restrictPure X) Y)
    (e : ∀ t, HEquiv (u.val (Augmented.coord (region (n+1)) t))) :
    Target d Y := by
  let a : Augmented.Shape (region (n+1)) :=
    ⟨(topGlobe _).obj,pure_globe _ _ (topGlobe _).globe⟩
  exact ⟨segal_of_equivalence h k u e,
    Augmented.Wall.transfer (closed _) (Disks.point _) (pure_globe _) a
      (topGlobe _).globe u h.injective k e (full_bound v)⟩

theorem replace (h : SegalFibrant (Support.thetaSystem (n+1)) X) (v : HasBound d X) :
    Target d (model X) :=
  restrict h v (model_segal h).injective (Row.replace _) (fun _ => Row.replace_equiv _ _)

variable {T : Pre (theta 4)} (k : CompleteSegal T) (u : Multi.Top T)
include k u

theorem degree₁ : Target 3 (model (first T)) :=
  replace (segal (segal (segal k.fibrant))) (first_bound k u)

theorem degree₂ : Target 2 (model (two T)) :=
  replace (segal (segal k.fibrant)) (two_bound k u)

theorem degree₃ : Target 1 (model (three T)) :=
  replace (segal k.fibrant) (three_bound k u)

theorem degree₄ : Target 0 (model T) :=
  replace k.fibrant (four_bound k u)

end Target

end
end WeakUnits.Theta.Positive.PureSite
