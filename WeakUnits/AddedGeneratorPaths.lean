module
public import WeakUnits.UnitLetters

@[expose] public section

/-! # A single test over the lower skeleton supplies every added generator path -/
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

theorem bottom_restrict (u : Subst G K) (t : v.Assignment K) (j : Fin 2) :
    v.bottom f j = restrictLower u (v.bottom t j) := by
  apply Site.Label.ext
  intro X s h
  apply (v.images j).congr
  exact (same (Subst.rename (f j)) (u.followed (Subst.rename (t j))) s h).trans
    (Subst.nerve_followed _ _ s)

theorem on_letter (r : ∀ w, G w → K w) (g : Sigma G) :
    (Subst.rename r).word ((letters₂ G).letter g) = (letters₂ K).letter ⟨_,r _ g.2⟩ :=
  read_inj rfl

theorem addition (a : Sigma G) (side : Bool) (d i : Nat) (e : Sigma E) (j : Fin 2) :
    v.point (v.extend η f) ((Subst.rename (embed a side d i)).word (blank e)) j =
      v.point η (blank e) j := by
  apply (v.images j).congr
  unfold blank
  rw [on_letter,on_letter,on_letter]
  rfl

theorem extra_path (p : v.UnitTest η) (l : (space (Base (Adjoin G)) Y).obj 1)
    (h : ∀ j, v.bottom (v.extend η f) j = atEnd l j)
    (a : Sigma G) (side : Bool) (d i : Nat) (e : Sigma E) :
    v.Along (v.extend η f) ((letters₂ (Adjoin G)).letter ⟨_,.extra a side d i e⟩) l := by
  let k := Subst.rename (embed a side d i)
  have t (j) : v.bottom η j = atEnd (restrictLower k l) j :=
    (v.bottom_restrict η k (v.extend η f) j).trans
      (congrArg (restrictLower k) (h j))
  have u := v.forward_edge η k k (v.extend η f) (blank e) (v.addition η f a side d i e)
    (p _ t e)
  unfold k blank at u
  rw [move_restrict,on_letter] at u
  exact u

end Values

end Comparison

end
end WeakUnits.Cells.Plane
