module
public import WeakUnits.LocalTests

@[expose] public section

/-! # Detecting local equivalences by any of the three marked mapping comparisons -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

variable (A) (p : Mor P (restrict (site n) X)) (h : (A.valid X).has p.plain)

abbrev object (A : Marking (globes n) P) := A.realization (Forms.thetaForms n)
abbrev label (A : Marking (globes n) P) := A.label (Forms.thetaForms n)

theorem triangle {q : Transform (object A) X} (e : (label A).seq (arrow (site n) q) = p)
    (T : Pre (theta n)) :
    (q.into T).thenMap (A.select (Forms.thetaForms n) T) = test A p h T := by
  subst p
  rfl

theorem adjoint_iff {q : Transform (object A) X} (e : (label A).seq (arrow (site n) q) = p) :
    Local q ↔ Presents A p h := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro k
  have b := (Disks.marked_chain A T k.fibrant k.complete.tests).1
  rw [← triangle A p h e T]
  exact ⟨fun a => a.comp b,HEquiv.cancel_right b⟩

theorem rectangles_iff :
    Presents A p h ↔ ∀ T : Pre (theta n), CompleteSegal T →
      HEquiv ((test A p h T).thenMap (Disks.comparison A T)) := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro k
  have e := Disks.marked_rect A T k.fibrant
  exact ⟨fun a => a.comp e,HEquiv.cancel_right e⟩

theorem pure_iff :
    Presents A p h ↔ ∀ T : Pre (theta n), CompleteSegal T →
      HEquiv ((test A p h T).thenMap
        ((PureSite.includeStrict A T).thenMap (PureSite.down A T))) := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro k
  have e := PureSite.marked_equiv A k.fibrant
  exact ⟨fun a => a.comp e,HEquiv.cancel_right e⟩

theorem universal : Presents A (label A) (A.label_marked _) :=
  fun T k => (Disks.marked_chain A T k.fibrant k.complete.tests).1
end
end Realization
end Positive
end WeakUnits.Theta
