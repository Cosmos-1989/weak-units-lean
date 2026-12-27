module
public import WeakUnits.SurvivingLetters

@[expose] public section

/-! # Moving prescribed lower paths along an arbitrary planar substitution -/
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

variable {G K L : U.Ends → Type}

abbrev Base (G : U.Ends → Type) := skeletonOf (pureNerve (two G))

def back (_f : Subst G K) {X} (s : (pureNerve (two K)).obj X) (h : (Base K).has s) :=
  Subst.lower G s ((on_skeleton s).mp h).2

theorem lands (f : Subst G K) {X} (s : (pureNerve (two K)).obj X) (h : (Base K).has s) :
    (Base G).has (back f s h) :=
  (on_skeleton _).mpr ((on_skeleton _).mp h)

theorem forward (f : Subst G K) {X} (s : (pureNerve (two K)).obj X) (h : (Base K).has s) :
    f.nerve.app (back f s h) = s := f.lower_back s _

def move (f : Subst G K) {n} (g : (space (Base G) Y).obj n) : (space (Base K) Y).obj n where
  val s h := g.val _ (lands f s h)
  natural u s h := (g.congr _ ((Base G).stable u (lands f s h))
    (Subst.lower_pull f u s _ _)).trans (g.natural u _ _)

theorem moved (f : Subst G K) (k : Subst G K) {n} (g : (space (Base G) Y).obj n)
    {X} (s : (pureNerve (two G)).obj X) (h : (Base G).has s) :
    (move f g).val (k.nerve.app s) h = g.val s h :=
  g.congr _ h (k.back_lower s ((on_skeleton _).mp h).2)

theorem same (f g : Subst G K) {X} (s : (pureNerve (two G)).obj X) (h : (Base G).has s) :
    f.nerve.app s = g.nerve.app s := by
  have k := ((on_skeleton _).mp h).2
  rw [← f.lower_eq s k,← g.lower_eq s k]

end Comparison

end
end WeakUnits.Cells.Plane
