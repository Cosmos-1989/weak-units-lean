module
public import WeakUnits.MarkedIdempotents

@[expose] public section

/-! # A choice-free marking by identity actions on parallel cells -/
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

variable {J : Support C}

theorem identity_mark (k : Binary A) (r : M.Detects R) (s : Cells.Hom L x x)
    (e : Acts L i hi R s) : (one X).saturation.has (M.label s) :=
  Action.saturated ((M.acts k r x s).mp e)

theorem recognition (d : A.Good J.wreathSystem) (r : M.Detects R) (s : Cells.Hom L x x) :
    Acts L i hi R s ↔ R _ (Cells.times L i hi s s) s ∧ (one X).saturation.has (M.label s) := by
  constructor
  · intro e
    exact ⟨e.1 _ s,M.identity_mark (d.spinal _) r s e⟩
  rintro ⟨q,e⟩
  exact (M.acts (d.spinal _) r x s).mpr
    ((Action.marked_idempotent d ((M.idempotent d r s).mp q)).mp e)

/-- Take the image of all identity representatives, with no choices of units. -/
def unitImage (L : Layer U.next) (i : Fin directions) (hi : i.val = d)
    (R : Parallel L) {T : Type} (j : ∀ {b}, L.X b → T) (v : T) : Prop :=
  ∃ a, ∃ x : U.X a, ∃ s : Cells.Hom L x x, Acts L i hi R s ∧ j s = v

theorem tests (k : Binary A) (r : M.Detects R) {T : Type}
    {j : ∀ {b}, L.X b → T} (p : T → (arr X).obj 0)
    (h : ∀ {b} (s : L.X b), p (j s) = M.label s) (v : T) (e : unitImage L i hi R j v) :
    (one X).saturation.has (p v) := by
  obtain ⟨a,x,s,q,rfl⟩ := e
  rw [h]
  exact M.identity_mark k r s q
end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
