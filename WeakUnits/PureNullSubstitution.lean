module
public import WeakUnits.PureObstruction

@[expose] public section

/-! # A null substitution suffices before a solution has been chosen on the larger term -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

variable (f : Site.NatMap P Q)

open Bar Bar.Diagram.Base
open Pasting (Homotopic)
open Pasting.Fillers (Acyclic)
namespace Step
variable (A : Step p) (H : Step (f.app p))
    (h : ∀ q, A.old q → H.old (f.app q))
    {Y : Pre (siteCat n)} {K : Simp} {U : Pasting.Sub K}
    (d : Problem H.smaller Y U)

open Pasting.Fillers (terminate basepoint)
variable (k : SegalFibrant (system n) Y)
include k

theorem pulled_loops {i : (Term.presentations p).Obj}
    (u : Obstruction.Connected (Term.presentations p).Hom i)
    (z : OneType (A.stage.target (problem f A H h d)))
    (s : (H.stage.family d).limit.obj 0) (v : (nerve (Term.presentations p)).obj 0) :
    Acyclic (problem f A H h d).solutions ↔
      NullLoops (((induced (change f p)).thenMap (H.atNerve d s)).thenMap (onGlobe f A H h d)) v :=
  A.loops _ k u z ((onCones f A H h d).app s) v

theorem pulled {j : (Term.presentations (f.app p)).Obj}
    (w : Homotopic (induced (change f p)) (induced (Bar.fix (Term.presentations p) j))) :
    Nonempty ((problem f A H h d).solutions.obj 0) := by
  obtain ⟨s⟩ := Acyclic.point (H.choices d k)
  apply (A.extends_iff _ k ((onCones f A H h d).app s)).mpr
  rw [substitution]
  let m := (H.atNerve d s).thenMap (onGlobe f A H h d)
  exact (null_iff _).mp (null_pull (change f p) w (asCone m))

theorem killed {j : (Term.presentations (f.app p)).Obj}
    (w : Homotopic (induced (change f p)) (induced (Bar.fix (Term.presentations p) j)))
    {i : (Term.presentations p).Obj} (u : Obstruction.Connected (Term.presentations p).Hom i)
    (z : OneType (A.stage.target (problem f A H h d))) :
    Acyclic (problem f A H h d).solutions :=
  A.one_type _ k u z (pulled f A H h d k w)

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
