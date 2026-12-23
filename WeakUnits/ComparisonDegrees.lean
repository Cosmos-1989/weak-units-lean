module
public import WeakUnits.SimultaneousWords
public import WeakUnits.CommonReplacement

@[expose] public section

/-! # The three relative comparison criteria for the same complete target -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Outer (CompleteSegal)
open Term (Source)
namespace Presents
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : CompleteSegal T) (v : Multi.Top T)
include u k v

theorem comparison₁ (S : Source (lower₁ R))
    (h : ∀ w : S.terms.New, Nonempty (Bar.Contracts (Term.presentations w.val))) :
    S.Relative :=
  S.terms.contractible_presentations S.maps (u.degree₁ k v).fibrant h

theorem comparison₂ (S : Source (lower₂ R)) (M : Source.Scale (lower₂ R))
    (step : ∀ A a, M.eligible A a → M.Rule A a) (h : ∀ w, M.eligible S w) :
    S.Relative :=
  Source.Scale.relative S M (u.degree₂ k v) step h

theorem comparison₃ (S : Source (lower₃ R)) (h : ∀ w, S.Connected w) :
    S.Relative :=
  S.terms.connected_presentations S.maps (u.degree₃ k v) h

end Presents

end
end WeakUnits.Theta.Positive.PureSite
