module
public import WeakUnits.ThickenedPorts

@[expose] public section

/-! # Equivalence tests on natural labellings at binary shapes and arbitrary ports -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

open Fold.Top (three)
variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

variable {q} {K : SetPre (siteCat 2)} (l : NatMap K ((raised Y).level 0))

def Accepts (q : Presents X Y) {x} (t : K.obj x) :=
  ((systemOf q).part x).has (l.app t)

theorem pull {x y} (f : (siteCat 2).hom x y) {t : K.obj y} (h : Accepts l q t) :
    Accepts l q (K.res f t) := by
  unfold Accepts
  rw [l.natural]
  exact (systemOf q).act f trivial h

variable (k : SegalFibrant (Support.thetaSystem 3) X) (c : Fold.Complete three X)
include k c

theorem from_ports {x} (t : K.obj x) (real : x ≠ (siteCat 2).pt)
    (v : ∀ a : Port x, Accepts l q (K.res a.val t)) : Accepts l q t := by
  cases x with
  | none => exact (real rfl).elim
  | some s =>
    apply (spot_test q s k c (l.app t)).mpr
    intro i j
    have e := (l.natural (atPort s i j).val t).trans (restrict_port s i j (Y := Y) _)
    exact (congrArg (Fold.invertible three q).has e).mp
      ((at_globe q _).mp (v (atPort s i j)))

theorem from_binary {i : Fin 2} (t : K.obj (Binary.pos i))
    (a : Accepts l q (K.res (Binary.port i 0).val t))
    (b : Accepts l q (K.res (Binary.port i 1).val t)) :
    Accepts l q (K.res (Binary.product i) t) := by
  apply pull l
  apply from_ports l k c t (Binary.real _)
  intro p
  obtain ⟨j,rfl⟩ := Binary.onto i p
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · exact a
  exact b

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
