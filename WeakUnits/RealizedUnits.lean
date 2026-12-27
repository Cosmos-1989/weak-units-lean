module
public import WeakUnits.LabelledTranslations

@[expose] public section

/-! # Weak units tested on the complete hom objects and their components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Cells
variable {B : Type} {d directions : Nat} {S : Signature B d directions} {U : Layer S}
  {L : Layer U.next} {i : Fin directions} {hi : i.val = d} {R : Parallel L} {a : B} {x y z : U.X a}

namespace Comparison
variable (M : Comparison A L i hi)

open Action
variable {J : Support C}

def Connected (p q : Cells.Hom L x y) :=
  ((hom X (M.point x) (M.point y)).obj C.pt).cls (M.labelled p) =
    ((hom X (M.point x) (M.point y)).obj C.pt).cls (M.labelled q)

def WeakUnit (s : Cells.Hom L x x) :=
  M.Connected (Cells.times L i hi s s) s ∧
    ∀ y : U.X a, Action.Equiv (leftOutput (M.labelled s) (M.point y)) ∧
      Action.Equiv (rightOutput (M.point y) (M.labelled s))

theorem connected (d : A.Good J.wreathSystem) (r : M.Detects R) (p q : Cells.Hom L x y) :
    M.Connected p q ↔ R _ p q :=
  (Action.rel_iff (d.endpoints C.pt)).symm.trans (r _ p q).symm

theorem weak_unit (d : A.Good J.wreathSystem) (r : M.Detects R) (s : Cells.Hom L x x) :
    M.WeakUnit s ↔ Acts L i hi R s :=
  (and_congr_left' (M.connected d r _ _)).trans (M.translates d r s)

def RealUnits (R : Parallel L) :=
  (∀ a (x y : U.X a) (p q : Cells.Hom L x y), M.Connected p q ↔ R _ p q) ∧
  (∀ a (x : U.X a), ∃ s : Cells.Hom L x x, M.WeakUnit s) ∧
  ∀ a (x : U.X a) (s : Cells.Hom L x x), (M.WeakUnit s ↔ Acts L i hi R s) ∧
    (M.WeakUnit s → ∀ b : (ob X).obj 0,
      IsIdentity (leftBase (M.labelled s) b) (leftOutput (M.labelled s) b) ∧
      IsIdentity (rightBase b (M.labelled s)) (rightOutput b (M.labelled s)))

theorem real_units (d : A.Good J.wreathSystem) (r : M.Detects R) : M.RealUnits R := by
  refine ⟨fun _ _ _ => M.connected d r,?_,fun _ _ s =>
    ⟨M.weak_unit d r s,fun h => M.translations_are_identities d r s ((M.weak_unit d r s).mp h)⟩⟩
  intro a x
  obtain ⟨s,l⟩ := M.has_translations d r a x
  exact ⟨s,(M.weak_unit d r s).mpr ((M.translates d r s).mp l)⟩
end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
