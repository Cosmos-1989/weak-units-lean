module
public import WeakUnits.InterpretedPadding

@[expose] public section

/-! # From a homotopy on change letters and unit actions to the change of generators -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}

namespace Values
variable (v : Values (paths E) Y)

variable (η : v.Units) {Q : ∀ j, Choices (v.letters j)}
    (H : ∀ j, Tracks (Q j) (v.images j)) (l : ∀ j, v.Acts η j (Q j))
include H l

theorem at_side (a : Domain G) (f : v.Assignment G) (w : a.terms.New) (R : Paths.Amount G)
    (h : ¬ (letters₂ (Adjoin G)).generated ((Adjoin.pad R).word w.val)) (j : Fin 2) :
    ∃ T : Globes.Representatives ((v.problem a f).globes w) ((v.problem a f).roots w)
        (Globes.pair ((v.problem a f).faces w j) ((v.insert η f a w R h).faces j)),
      ∀ i, Nonempty (T.letters i) := by
  rw [← v.ends η f a w R h j]
  exact ⟨(H j).representatives _ _ a w (v.choices η f R j (l j)),
    (H j).available _ _ a w (v.choices η f R j (l j))⟩

theorem changes : v.Changes η := by
  intro G a f w R h
  let t := v.at_side η H l a f w R h
  exact ⟨⟨fun j => (t j).choose,(t 0).choose_spec⟩⟩

theorem relative_of_tracks (k : Target 2 Y) (c : ContractsPadding E) (p : v.UnitTest η)
    (a : Domain G) (f : v.Assignment G) : (v.problem a f).Relative :=
  v.relative η k c p (v.changes η H l) a f

end Values

end Comparison

end
end WeakUnits.Cells.Plane
