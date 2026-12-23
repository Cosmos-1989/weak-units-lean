module
public import WeakUnits.ShortSite

@[expose] public section

/-! # One injective replacement supplies all four truncation levels -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Outer (CompleteSegal)
open Outer.UnitPaths.Globe (boundaries HasBound full_bound cutLast first two three four_bound
  first_bound two_bound three_bound segal)
open Pasting.Fillers (Level)

structure Presents (X : Pre (theta n)) (Y : Pre (siteCat n)) where
  fibrant : InjectiveFibrant Y
  compare : Transform (restrictPure X) Y
  equivalence : ∀ t, HEquiv (compare.val (Augmented.coord (region n) t))

namespace Presents

def canonical {X : Pre (theta n)} (h : SegalFibrant (Support.thetaSystem n) X) :
    Presents X (model X) :=
  ⟨(model_segal h).injective,Row.replace _,fun _ => Row.replace_equiv _ _⟩

variable {X : Pre (theta (n+1))} {Y : Pre (siteCat (n+1))}

def lower (u : Presents X Y) : Presents (cutLast X) (Lower.restrict Y) where
  fibrant := Lower.injective u.fibrant
  compare := Augmented.map ((Augmented.forgetMap u.compare).pull (Lower.included n))
  equivalence _ := u.equivalence _

theorem target {d : Nat} (u : Presents X Y) (h : SegalFibrant (Support.thetaSystem (n+1)) X)
    (b : HasBound d X) : Target d Y :=
  Target.restrict h b u.fibrant u.compare u.equivalence

variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : CompleteSegal T) (v : Multi.Top T)

abbrev lower₃ (R : Pre (siteCat 4)) := Lower.restrict R
abbrev lower₂ (R : Pre (siteCat 4)) := Lower.restrict (lower₃ R)
abbrev lower₁ (R : Pre (siteCat 4)) := Lower.restrict (lower₂ R)

include u k v

theorem degree₁ : Target 3 (lower₁ R) :=
  u.lower.lower.lower.target (segal (segal (segal k.fibrant))) (first_bound k v)

theorem degree₂ : Target 2 (lower₂ R) :=
  u.lower.lower.target (segal (segal k.fibrant)) (two_bound k v)

theorem degree₃ : Target 1 (lower₃ R) :=
  u.lower.target (segal k.fibrant) (three_bound k v)

theorem degree₄ : Target 0 R :=
  u.target k.fibrant (four_bound k v)

end Presents

end
end WeakUnits.Theta.Positive.PureSite
