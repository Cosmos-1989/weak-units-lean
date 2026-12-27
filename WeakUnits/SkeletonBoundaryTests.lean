module
public import WeakUnits.HigherFrames
public import WeakUnits.BoundaryTransport
public import WeakUnits.EnrichedYoneda
public import WeakUnits.ResolutionLabels
public import WeakUnits.FixedFibration

@[expose] public section

/-! # Boundary generators for the restriction of a diagram to a skeleton -/

namespace WeakUnits.Theta
open Site
open Pasting (Simp SimpIso KanFibration TrivialFibration Truncated HEquiv)
open Pasting.Skeleta (Higher higher_iso zero_fibres)
open Positive Entire SmallObject
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {X Y T : Pre C} {n r : Nat}
noncomputable section

namespace TopTests

def cell (d : Height S) (w : C.Obj) := (d.sk w).embed.const

theorem mono (d : Height S) (w : C.Obj) : Mono (cell d w) :=
  fun _ _ _ _ e => Subtype.ext e

theorem restriction (d : Height S) (w : C.Obj) (T : Pre C) :
    Higher r ((cell d w).into T) ↔ Higher r ((d.unit T).val w) := by
  apply higher_iso (Entire.yoneda w T) (Attachment.labels (d.sk w) T)
  intro n q
  apply Label.ext
  intro x f h
  exact (q.natural f (C.unit w,Pasting.Arrow.ident n)).symm.trans
    (congrArg (fun g => (q.val x).app (m := n) (g,Pasting.Arrow.ident n)) (C.right f))

def test (r : Nat) (d : Height S) (w : C.Obj) (m : Nat) :=
  Frame.generator (cell d w) (r+m)

theorem valid (k : Higher r ((d.unit T).val w)) (m : Nat) :
    TrivialFibration ((test r d w m).inc.into T) :=
  Frame.higher_valid _ ((restriction _ _ _).mpr k) _ (Nat.le_add_right _ _)

theorem criterion (l : ∀ m, Extends (test r d w m).inc T) : Higher r ((d.unit T).val w) :=
  (restriction _ _ _).mp (Frame.higher_criterion (cell d w) (mono _ _) l)

theorem fibres (k : InjectiveFibrant T) :
    Higher 2 ((d.unit T).val w) ↔ ∀ b, Truncated (Pasting.Arc.fibre ((d.unit T).val w) b).toSimp :=
  zero_fibres (d.unit_fibration k _)

end TopTests
end
end WeakUnits.Theta
