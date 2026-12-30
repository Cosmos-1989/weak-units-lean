module
public import WeakUnits.ConnectedPresentations

@[expose] public section

/-! # The intrinsic generator test and strict descent through every proper factor -/
namespace WeakUnits.Theta.Positive.PureSite.Term
open Site Ordinary Bar
noncomputable section
variable {n : Nat} {P Q : SetPre (siteCat n)}
    {J K : Category.{0,0}} {p : Cell P} {q : Cell Q}

/-- A grading of the actual top terms, specified without a syntax
of representatives. Its role is to separate the generators and to
make the proper-factor filtration well founded. -/
structure Grading (G : Cell P → Prop) where
  count : Cell P → Nat
  positive : ∀ x, 0 < count x
  unit : ∀ x, G x ↔ count x = 1
  decreases : Ranked count

namespace Grading
variable {G : Cell P → Prop} {H : Cell Q → Prop}

theorem smaller (w : Grading G) {p r : Cell P} (h : Factor P p r) :
    w.count p < w.count r := by
  induction h with
  | single h => exact w.decreases h
  | tail _ h k => exact Nat.lt_trans k (w.decreases h)

def minimal (w : Grading G) (p : Cell P) : Step p :=
  canonical p (fun h => Nat.lt_irrefl _ (w.smaller h))

theorem minimal_old (w : Grading G) (p r : Cell P) :
    (w.minimal p).old r ↔ Factor P r p := Iff.rfl

def across (w : Grading G) (u : SetIso P Q)
    (m : ∀ x, G x ↔ H (u.to.app x)) : Grading H where
  count x := w.count (u.inv.app x)
  positive x := w.positive _
  unit x := by
    have e := m (u.inv.app x)
    rw [u.right] at e
    exact e.symm.trans (w.unit _)
  decreases := fun _ _ h => w.decreases (direct_image u.inv h)

end Grading

end
end WeakUnits.Theta.Positive.PureSite.Term
