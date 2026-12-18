module
public import WeakUnits.StrictDerived
public import WeakUnits.RunUniqueness
public import WeakUnits.AdjoiningUnits

@[expose] public section

/-! # Extending rows of simplicial presheaves to outer positive theta shapes -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

abbrev lattice (C : Cat) := inj (Wide.all C)
abbrev index (C : Cat) := next (identical (Wide.all C))
abbrev extended (R : Space (lattice C)) : Space (Unital.outer C) := Ran.Strict.obj (index C) R
abbrev restrictRows (P : Space (Unital.outer C)) := P.pull (index C)
abbrev ε (R : Space (lattice C)) : Mor (restrictRows (extended R)) R :=
  Ran.Strict.counit (index C) R

def act (R : Space (lattice C)) {m n : Nat} (u : Arrow m n) (h : Increasing u) (f : C.hom s t) :
    Map (R.obj (n,t)) (R.obj (m,s)) := R.act (u,f) ⟨h,trivial⟩

variable (R : Space (lattice C)) {Z : Simp}

theorem act_comp {u : Arrow a b} {v : Arrow b d} (h : Increasing u) (l : Increasing v)
    (f : C.hom s t) (g : C.hom t r) (q : (R.obj (d,r)).obj n) :
    (act R u h f).app ((act R v l g).app q) =
      (act R (u.comp v) (h.comp l) (C.mul f g)).app q :=
  R.comp (x := (a,s)) (y := (b,t)) (z := (d,r)) (u,f) (v,g) ⟨h,trivial⟩ ⟨l,trivial⟩ q

structure Objects (R : Space (lattice C)) (Z : Simp) where
  iso : ∀ t, SimpIso (R.obj (0,t)) Z
  comm : ∀ {s t n} (f : C.hom s t) (z : (R.obj (0,t)).obj n),
    (iso s).to.app ((act R (Arrow.ident 0) (Increasing.ident _) f).app z) = (iso t).to.app z

theorem fibrant (k : Fibrant R) : Fibrant (extended R) :=
  Ran.Strict.fibrant (index C) k

def extend {P : Space (Unital.outer C)} (f : Mor (restrictRows P) R) := Ran.Strict.lift (P := P) f

theorem counit {P : Space (Unital.outer C)} (f : Mor (restrictRows P) R) :
    ((extend R f).pull (index C)).seq (ε R) = f := Ran.Strict.right f

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
