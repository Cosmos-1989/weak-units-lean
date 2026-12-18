module
public import WeakUnits.MarkedLift
public import WeakUnits.CoveredMarking
public import WeakUnits.DiagramHomotopy
public import WeakUnits.SaturatedSquare

@[expose] public section

/-! # Mapping spaces depend only on the components meeting the markings -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Marking
variable {B : Collapses C} {A : Marking B P} {D : Marking B Q} {f : Mor P Q}

def Matches (A : Marking B P) (D : Marking B Q) (f : Mor P Q) :=
  (∀ i u, A.has i u → ∃ v, D.has i v ∧ (Q.obj _).cls ((f.val _).app u) = (Q.obj _).cls v) ∧
  (∀ i v, D.has i v → ∃ u, A.has i u ∧ (Q.obj _).cls ((f.val _).app u) = (Q.obj _).cls v)

namespace Matches
variable (h : Matches A D f)

theorem move {x y : (Q.obj (B.upper i)).obj 0} (s : Mor Q (restrict W T))
    (e : (Q.obj _).cls x = (Q.obj _).cls y) :
    (T.act (B.arrow i)).saturation.has ((s.val _).app x) ↔
      (T.act (B.arrow i)).saturation.has ((s.val _).app y) := by
  erw [Pasting.ComponentsOf.image_zero,Pasting.ComponentsOf.image_zero]
  exact exists_congr fun _ => iff_of_eq (congrArg (Eq _) (congrArg (s.val _).components e))

include h
theorem on_points (s : Mor Q (restrict W T)) :
    (A.valid T).has (f.seq s).plain ↔ (D.valid T).has s.plain := by
  rw [A.on_vertices,D.on_vertices]
  constructor
  · intro k i v a
    obtain ⟨u,r,e⟩ := h.2 i v a
    exact (move (i := i) s e).mp (k i u r)
  intro k i u a
  obtain ⟨v,r,e⟩ := h.1 i u a
  exact (move (i := i) s e).mpr (k i v r)

theorem reflects (s : (Q.maps (restrict W T)).obj n) :
    (A.valid T).has ((f.into _).app s) ↔ (D.valid T).has s := by
  let t := (Q.maps (restrict W T)).act (Arrow.pick 0) s
  have w : (Q.maps _).quotient.app t = (Q.maps (restrict W T)).quotient.app s :=
    (Q.maps (restrict W T)).quotient.natural (Arrow.pick 0) s
  rw [← Mor.plain_forget t] at w
  let g := f.into (restrict W T)
  have a := (g.quotient_natural _).trans ((congrArg g.components w).trans (g.quotient_natural s).symm)
  exact Iff.trans ⟨A.components a.symm,A.components a⟩
    ((on_points h (Mor.forget t)).trans ⟨D.components w,D.components w.symm⟩)

def pre (h : Matches A D f) (T : Pre C) : Map (D.valid T).toSimp (A.valid T).toSimp :=
  Pasting.ComponentsOf.cut (f.into _) (fun {_ s} => (h.reflects s).mpr)

theorem equiv (w : f.Weak) (k : Fibrant (restrict W T)) : HEquiv (h.pre T) :=
  Pasting.ComponentsOf.equiv (Mor.into_equiv w (Fibrant.strong k))
    (fun e => D.components e) (fun e => A.components e) (fun s => h.reflects s)

end Matches

end Marking
end Positive
end WeakUnits.Theta
