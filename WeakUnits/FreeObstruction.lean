module
public import WeakUnits.FreePresentations
public import WeakUnits.ObstructionCriterion

@[expose] public section

/-! # The obstruction theorem for free extensions in dimensions one to three -/

namespace WeakUnits.Cells.Native.FreeSource
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagram Plane.PathCode
open Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}

open PureSite.Term (Cell Factor)

variable {n : Nat} {P : SetPre (siteCat n)}

/-- All endpoint pairs and all prescribed boundary paths. The first
assertion exhibits the minimal attaching pair of Section 9. The
second also permits unrelated terms in the old part. -/
def ObstructionAt (p : Cell P) (Y : Pre (siteCat n)) (r : Nat) : Prop :=
  (∃ A : PureSite.Term.Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  ∀ (A : PureSite.Term.Step p) (e : Fin 2 → (space (full A.larger) Y).obj 0)
    (g : (space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = Pasting.Arc.atEnd g j),
      A.Criterion e g h r

theorem obstruction_at {N : System initial.{0} (site n)} {I : Type} (L : Alphabet N I)
    {p : Alphabet.Word N} (w : ¬ L.generated p)
    {Y : Pre (siteCat n)} {r : Nat} (k : PureSite.Target (r+1) Y)
    (a : 1 < r → Nonempty (Bar.Contracts (PureSite.Term.presentations p))) :
    ObstructionAt p Y r := by
  let R := L.family Alphabet.universe_closed (fun _ _ => trivial)
  let t : R.New := ⟨p,trivial,w⟩
  obtain ⟨_,v⟩ := L.components p w
  exact ⟨⟨R.stage t,fun _ => Iff.rfl⟩,fun A e g h => A.criterion_of_index e g h k v a⟩

/-- Lemma 9.2 for any complete four-dimensional model. All three
conclusions refer to a single pure presentation of that model. -/
theorem lemma_9_2 {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p → ObstructionAt p (Presents.lower₁ R) 2) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p → ObstructionAt p (Presents.lower₂ R) 1) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p → ObstructionAt p (Presents.lower₃ R) 0) :=
  ⟨fun E p h => obstruction_at _ h (u.degree₁ k z) (fun _ => contracts₁ E p h),
    fun _ _ h => obstruction_at _ h (u.degree₂ k z) (by omega),
    fun _ _ h => obstruction_at _ h (u.degree₃ k z) (by omega)⟩

end
end WeakUnits.Cells.Native.FreeSource
