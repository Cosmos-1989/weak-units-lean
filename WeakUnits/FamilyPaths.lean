module
public import WeakUnits.PureFiltration
public import WeakUnits.PathsOnParts
public import WeakUnits.PathDegrees

@[expose] public section

/-! # The well-founded family argument for relative comparison -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
open Bar
namespace Range
variable (R : Range P) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (sections R.right) Y).obj 0)

abbrev ends (w : R.New) (j : Fin 2) : (space (full (R.stage w).larger) Y).obj 0 :=
  (PathRestriction.asFull (R.filtration.piece w) Y).app
    ((select Y (R.filtration.inside w)).app (e j))

def Ready (w : R.New) : Prop :=
  PathRestriction.All (select Y (top (R.stage w).smaller)) (R.ends e w)

abbrev Relative : Prop := PathRestriction.All (select Y R.initial) e

theorem induction (k : InjectiveFibrant Y) (h : ∀ w, R.Ready e w) : R.Relative e := by
  apply R.filtration.paths k e
  intro w
  exact PathRestriction.on_part (R.filtration.attach w) _ (h w)

theorem trivial_restriction (k : InjectiveFibrant Y) (h : ∀ w, R.Ready e w) :
    TrivialFibration (Pasting.Fillers.FixedMaps.push
      (Indexed.endpoints (select Y R.initial) e)) := by
  intro L U V i
  exact PathRestriction.trivial_push _ _ (select_fib k R.initial) (R.induction e k h) i

theorem contractible_presentations (k : SegalFibrant (system n) Y)
    (h : ∀ w : R.New, Nonempty (Contracts (Term.presentations w.val))) :
    R.Relative e := by
  apply R.induction e k.injective
  intro w g v L W
  exact (R.stage w).path_contraction _ _ v k (Classical.choice (h w)) W

def Connected (w : R.New) := ∃ i, Obstruction.Connected (Term.presentations w.val).Hom i

theorem connected_presentations (k : Target 1 Y) (h : ∀ w, R.Connected w) :
    R.Relative e := by
  apply R.induction e k.fibrant.injective
  intro w g v L W
  obtain ⟨_,u⟩ := h w
  exact (R.stage w).automatic _ _ v u k W

/-- The residual local problem in degree two is existence, with its exact
    prescribed path on the proper-factor subpresheaf. -/
def ExistsAt (w : R.New) := ∀ g : (space (R.stage w).smaller Y).obj 1,
  (∀ j, (select Y (top (R.stage w).smaller)).app (R.ends e w j) = atEnd g j) →
    ∃ t, (∀ j, atEnd t j = R.ends e w j) ∧ (select Y (top (R.stage w).smaller)).app t = g

theorem from_existence (k : Target 2 Y) {w : R.New} (h : R.Connected w)
    (t : R.ExistsAt e w) : R.Ready e w := by
  intro g v L W
  obtain ⟨_,u⟩ := h
  obtain ⟨s,l,r⟩ := t g v
  exact (R.stage w).contractible_if_exists _ _ v u k (Interval.from_edge l r) W

theorem degree_two (k : Target 2 Y) (h : ∀ w, R.Connected w) (t : ∀ w, R.ExistsAt e w) :
    R.Relative e := R.induction e k.fibrant.injective (fun w => R.from_existence e k (h w) (t w))

end Range


end Term

end
end WeakUnits.Theta.Positive.PureSite
