module
public import WeakUnits.PreservedArms

@[expose] public section

/-! # Lemma 10.3 with the all-arms minimum and actual labelled pure presentations -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Selection
variable (a : Selection p)

theorem simple : Simple (readDisk a.expanded) :=
  Padding.simple_pad a.pivot.padding a.shield.simple

theorem preserved :
    exterior (widths E) (readDisk a.expanded) = exterior (widths E) (readDisk p) :=
  (on_simple _ a.simple).trans (Padding.invariant a.pivot.M a.shield a.minimal)

theorem genuine (b : 2 ≤ number (widths E) (readDisk p)) :
    ¬ (letters₂ (Adjoin (Tagged G))).generated a.expanded := by
  intro h
  have t : number (widths E) (readDisk a.expanded) ≤ 1 := includes_few _ _ h
  rw [a.count] at t
  omega

theorem smaller (h : Seamless (readDisk p)) (b : 2 ≤ number (widths E) (readDisk p))
    {q : Alphabet.Word (two (Adjoin (Tagged G)))}
    (v : Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q a.expanded) :
    order (grade (widths E) (readDisk q)) (grade (widths E) (readDisk p)) :=
  grade_after _ v (a.connected h)
    (by rw [a.count]; exact Nat.lt_of_lt_of_le (by decide) b) a.count (Nat.le_of_eq a.preserved)

end Selection

/-- The same substitution has a nullhomotopic action on the full
subdivision nerve and strict descent for every iterated proper factor. -/
theorem lemma_10_3 (h : Seamless (readDisk p)) (b : 2 ≤ number (widths E) (readDisk p)) :
    ∃ a : Selection p,
      (∃ j, Pasting.Homotopic (Bar.induced (Term.change a.subst.nerve (name (widths E) p)))
        (Bar.induced (Bar.fix (Term.presentations (name (widths E) p)) j))) ∧
      Seamless (readDisk a.expanded) ∧ Simple (readDisk a.expanded) ∧
      ¬ (letters₂ (Adjoin (Tagged G))).generated a.expanded ∧
      number (widths E) (readDisk a.expanded) = number (widths E) (readDisk p) ∧
      exterior (widths E) (readDisk a.expanded) = exterior (widths E) (readDisk p) ∧
      ∀ ⦃q⦄, Term.Factor (pureNerve (two (Adjoin (Tagged G)))) q a.expanded →
        order (grade (widths E) (readDisk q)) (grade (widths E) (readDisk p)) := by
  obtain ⟨a⟩ := select h b
  exact ⟨a,a.contract h b,a.connected h,a.simple,a.genuine b,a.count,a.preserved,
    fun _ => a.smaller h b⟩

end
end WeakUnits.Cells.Plane.Paths.Arms
