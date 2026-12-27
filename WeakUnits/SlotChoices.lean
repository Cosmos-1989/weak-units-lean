module
public import WeakUnits.TracksOnLetters

@[expose] public section

/-! # Extending choices on precisely those letters which occur in the word -/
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

variable {G K L : U.Ends → Type}

namespace Domain
variable (a : Domain G) (w : a.terms.New)

abbrev origin (i : Slot a w) : Sigma G :=
  Classical.choose (show (letters₂ G).generated i.val from i.property.1)

theorem recover (i : Slot a w) : (letters₂ G).letter (a.origin w i) = i.val :=
  Classical.choose_spec (show (letters₂ G).generated i.val from i.property.1)

theorem origin_inj : Function.Injective (a.origin w) := by
  intro i j e
  exact Subtype.ext ((a.recover w i).symm.trans
    ((congrArg (letters₂ G).letter e).trans (a.recover w j)))

theorem add_missing {R : Sigma G → Type} (pos : ∀ g, Nonempty (R g))
    (h : ∀ i, R (a.origin w i)) : ∃ c : ∀ g, R g, ∀ i, c (a.origin w i) = h i := by
  have t (g : Sigma G) : ∃ p : R g, ∀ i (e : a.origin w i = g), e ▸ h i = p := by
    by_cases m : ∃ i, a.origin w i = g
    · obtain ⟨i,rfl⟩ := m
      refine ⟨h i,fun j e => ?_⟩
      cases a.origin_inj w e
      rfl
    exact ⟨Classical.choice (pos g),fun i e => (m ⟨i,e⟩).elim⟩
  exact ⟨fun g => (t g).choose,fun i => ((t _).choose_spec i rfl).symm⟩

abbrev simple : Term.AtomicFamily (a.terms.before w).start :=
  fun _ k => (letters₂ G).atomic k.1

abbrev attachment := (a.simple w).globes
abbrev cut {n} (b : Scene G Y n) := (select Y (top (a.terms.filtration.piece w))).app b

theorem slot_value {n} (b : Scene G Y n) (i : Slot a w) :
    (Globes.slot (a.attachment w) Y i).app ((select Y (a.terms.ground w)).app (a.cut w b)) =
      b.val ((letters₂ G).letter (a.origin w i)) trivial :=
  b.congr _ _ (((pureNerve (two G)).ident i.val).trans (a.recover w i).symm)

end Domain

end Comparison

end
end WeakUnits.Cells.Plane
