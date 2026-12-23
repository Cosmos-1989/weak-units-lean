module
public import WeakUnits.UniqueRowLabels
public import WeakUnits.WeakRightExtension

@[expose] public section

/-! # Straightening leaves the right extension unchanged -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Fixed

open Unital.Ordinal (atVertex)
variable {R Q : Space (lattice C)}

open Unital.Extension (atPoint fromPoint node pointed by_comp)
open Ran.Strict (lift right one restrictTo)
variable {P : Space (Unital.outer C)}

theorem back_forward (R : Space (lattice C)) :
    (back R).seq (forward R) = (extended (obj R)).id := by
  apply Ran.Strict.one
  apply forget_one (P := extended (obj R))
  have e := congrArg (fun q => ((back R).pull (index C)).seq (Mor.seq q (forget R))) (to_label R)
  exact e.trans (from_label R)

theorem forward_back (R : Space (lattice C)) :
    (forward R).seq (back R) = (extended R).id := by
  apply Ran.Strict.one
  have e := congrArg (fun q => ((forward R).pull (index C)).seq q) (from_label R)
  exact e.trans (congrArg (fun q => Mor.seq q (forget R)) (to_label R))

def iso (R : Space (lattice C)) (S : Shape C) :
    SimpIso ((extended (obj R)).obj S) ((extended R).obj S) where
  to := (back R).val S
  inv := (forward R).val S
  left z := congrArg (fun q => (Mor.val q S).app z) (back_forward R)
  right z := congrArg (fun q => (Mor.val q S).app z) (forward_back R)

theorem fibrant_obj (k : Fibrant R) : Fibrant (extended (obj R)) := by
  intro P Q f l v g
  obtain ⟨a,e⟩ := fibrant R k f l v (g.seq (back R))
  exact ⟨a.seq (forward R),(congrArg (fun q => Mor.seq q (forward R)) e).trans
    (congrArg (fun q => Mor.seq g q) (back_forward R))⟩

theorem natural (R : Space (lattice C)) :
    (Ran.Strict.compare (index C) (obj R)).seq (Ran.map (index C) (forget R)) =
      (back R).seq (Ran.Strict.compare (index C) R) := by
  have f := congrArg (fun g => (Ran.unit (index C) (extended (obj R))).seq
    (Ran.map (index C) g)) (from_label R).symm
  exact f.trans (congrArg (fun g => Mor.seq g (Ran.map (index C) (ε R)))
    (Ran.unit_natural (index C) (back R)))

theorem compare_weak (k : Fibrant R) (h : Globular R) :
    Mor.Weak (Ran.Strict.compare (index C) (obj R)) := by
  intro S
  have e := Ran.map_weak (F := index C) (forget R) (kan_rows k) (Probes.object_kan k) (forget_weak k h) S
  apply HEquiv.cancel_right e
  change HEquiv (((Ran.Strict.compare (index C) (obj R)).seq (Ran.map (index C) (forget R))).val S)
  rw [natural]
  exact (HEquiv.of_iso (iso R S)).comp (Ran.Strict.weak (F := index C) k _)

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
