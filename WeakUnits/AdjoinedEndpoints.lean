module
public import WeakUnits.AddedGeneratorPaths

@[expose] public section

/-! # The old and new generator slots of a padded comparison -/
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

variable (η : v.Units) (f : v.Assignment G)

variable (a : Domain G) (w : a.terms.New) (R : Paths.Amount G)

theorem lift_factor (g : Sigma G)
    (h : Term.Factor (pureNerve (two (Adjoin G))) ((letters₂ (Adjoin G)).letter
      (Adjoin.lifted g)) ((Adjoin.pad R).word w.val)) :
    Term.Factor (pureNerve (two G)) ((letters₂ G).letter g) w.val := by
  have p := Footprint.from_factor h
  unfold Paths.Present at p
  rw [Subst.disk,Adjoin.multiplicity] at p
  exact (Footprint.iff_factor w.property.2).mp p

abbrev enlarged := v.problem (Domain.all (Adjoin G)) (v.extend η f)

variable (h : ¬ (letters₂ (Adjoin G)).generated ((Adjoin.pad R).word w.val))

def insert : (v.problem a f).Substitution w where
  target := v.enlarged η f
  map := (Adjoin.pad R).nerve
  hit := ⟨trivial,h⟩

abbrev newWord : (Domain.all (Adjoin G)).terms.New :=
  ⟨(Adjoin.pad R).word w.val,trivial,h⟩

abbrev liftPath (g : (space ((v.problem a f).base w) Y).obj 1) :=
  move (Adjoin.pad R) (v.lowerPath a f w g)

theorem extended_ends (g : (space ((v.problem a f).base w) Y).obj 1)
    (k : (v.problem a f).Input w g) (j : Fin 2) :
    v.bottom (v.extend η f) j = atEnd (v.liftPath f a w R g) j := by
  have eq := v.bottom_restrict f (Adjoin.pad R) (v.extend η f) j
  apply (move_restrict (Adjoin.pad R) (v.bottom (v.extend η f) j)).symm.trans
  exact congrArg (move (Adjoin.pad R)) (eq.symm.trans (v.input_end a f w g k j))

theorem old_path (g : (space ((v.problem a f).base w) Y).obj 1)
    (k : (v.problem a f).Input w g) (t : Sigma G)
    (p : Term.Factor (pureNerve (two (Adjoin G))) ((letters₂ (Adjoin G)).letter
      (Adjoin.lifted t)) ((Adjoin.pad R).word w.val)) :
    v.Along (v.extend η f) ((letters₂ (Adjoin G)).letter (Adjoin.lifted t))
      (v.liftPath f a w R g) := by
  let i : Slot a w := ⟨_,⟨t,rfl⟩,lift_factor a w R t p⟩
  have u := v.mark_edge a f w g k (Adjoin.pad R) (v.extend η f) (fun _ y => .old y)
    (fun _ _ _ => rfl) i
  change v.Along _ ((Subst.rename (K := Adjoin G) (fun _ y => .old y)).word
    ((letters₂ G).letter t)) _ at u
  rw [on_letter] at u
  exact u

end Values

end Comparison

end
end WeakUnits.Cells.Plane
