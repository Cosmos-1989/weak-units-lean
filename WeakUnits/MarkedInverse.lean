module
public import WeakUnits.MarkedClasses
public import WeakUnits.DerivedStrictification

@[expose] public section

/-! # Marked homotopy inverses of fibrant diagrams -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Mor
variable {f g : Mor P Q}

theorem at_object (e : (P.maps Q).cls f.plain = (P.maps Q).cls g.plain) (x : C.Obj) :
    Homotopic (f.val x) (g.val x) := by
  rw [← Ran.local_strict f x,← Ran.local_strict g x]
  exact Ran.local_path (congrArg (Ran.asDerived P Q).components e) x

theorem at_vertex (e : (P.maps Q).cls f.plain = (P.maps Q).cls g.plain)
    (t : (P.obj x).obj 0) : (Q.obj x).cls ((f.val x).app t) = (Q.obj x).cls ((g.val x).app t) :=
  ((Q.obj x).quotient_zero _).symm.trans (((at_object e x).same t).trans ((Q.obj x).quotient_zero _))

end Mor

namespace Marking
variable {B : Collapses C} {A : Marking B P} {D : Marking B Q} {f : Mor P Q}

theorem Matches.reverse (h : Matches A D f) {g : Mor Q P}
    (e : (P.maps P).cls (f.seq g).plain = (P.maps P).cls P.id.plain) : Matches D A g := by
  have v (i : B.kind) (u : (P.obj (B.upper i)).obj 0) (z : (Q.obj (B.upper i)).obj 0)
      (c : (Q.obj _).cls ((f.val _).app u) = (Q.obj _).cls z) :
      (P.obj _).cls ((g.val _).app z) = (P.obj _).cls u :=
    (congrArg (g.val _).components c.symm).trans (Mor.at_vertex e u)
  constructor
  · intro i z a
    obtain ⟨u,p,c⟩ := h.2 i z a
    exact ⟨u,p,v i u z c⟩
  intro i u a
  obtain ⟨z,p,c⟩ := h.1 i u a
  exact ⟨z,p,v i u z c⟩

theorem Matches.inverse (h : Matches A D f) (d : f.Weak) (k : Fibrant P) (l : Fibrant Q) :
    ∃ g : Mor Q P, g.Weak ∧ Matches D A g ∧
      (P.maps P).cls (f.seq g).plain = (P.maps P).cls P.id.plain ∧
      (Q.maps Q).cls (g.seq f).plain = (Q.maps Q).cls Q.id.plain := by
  obtain ⟨g,e,w⟩ := Mor.inverse d k l
  exact ⟨g,fun x => ⟨f.val x,Mor.at_object w x,Mor.at_object e x⟩,h.reverse e,e,w⟩

end Marking
end Positive
end WeakUnits.Theta
