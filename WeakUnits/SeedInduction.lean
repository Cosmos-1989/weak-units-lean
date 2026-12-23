module
public import WeakUnits.LowerFactors
public import WeakUnits.PathAdjustment

@[expose] public section

/-! # The simultaneous induction step in degree two -/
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

/-- Restore the exact input on every proper factor. A seed need only
    agree on the initial fragment of the word. -/
theorem restore (w : R.New) (k : InjectiveFibrant Y) (h : R.Prior e w)
    (t : R.Seed e w) : R.ExistsAt e w := by
  intro g u
  let i : Below (R.filtration.boundary w) (R.filtration.piece w) := R.filtration.attach w
  let j : Below (sections (R.before w).left) (sections (R.before w).right) := (R.before w).initial
  let b := (PathRestriction.fromOld i Y).app g
  have m (a) : (select Y i).app (R.endpoints e w a) = atEnd b a :=
    congrArg (PathRestriction.fromOld i Y).app (u a)
  have v (a) : (select Y j).app (R.lowerEnds e w a) = atEnd ((select Y j).app b) a :=
    congrArg (select Y j).app (m a)
  obtain ⟨s,f,d⟩ := t _ v
  obtain ⟨r,l,p⟩ := PathRestriction.correct (q := select Y j) (select_fib k i)
    (R.endpoints e w) b m (R.lower e w k h _ v) s f d
  exact ⟨(PathRestriction.asFull _ Y).app r,
    fun a => congrArg (PathRestriction.asFull _ Y).app (l a),
    congrArg (PathRestriction.asOld i Y).app p⟩

variable (k : Target 2 Y)
include k

theorem inductive_step (w : R.New) (c : R.Connected w)
    (h : R.Prior e w) (t : R.Seed e w) : R.Ready e w :=
  R.from_existence e k c (R.restore e w k.fibrant.injective h t)

theorem seeded (c : ∀ w, R.Connected w)
    (step : ∀ w, R.Prior e w → R.Seed e w) : R.Relative e := by
  apply R.induction e k.fibrant.injective
  intro w
  induction w using R.wf.induction with
  | h w ih => exact R.inductive_step e k w (c w) ih (step w ih)

end Range


end Term

end
end WeakUnits.Theta.Positive.PureSite
