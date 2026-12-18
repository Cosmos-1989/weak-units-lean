module
public import WeakUnits.RelativeDescent

@[expose] public section

/-! # A strict descended map and its comparison homotopy fixed on the lower part -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Descent
open Pasting.MappingCylinder
variable {L : C.Obj → Prop} {f : Mor P Q}

namespace Solution
variable {g : Mor P R} (s : Solution f L g)

def map : Mor Q R := f.back.seq s.extend

theorem fixed (l : L x) (u : (P.obj x).obj n) :
    (s.map.val x).app ((f.val x).app u) = (g.val x).app u :=
  s.agrees (v := cap (f.val x) ((f.val x).app u)) (.inr ⟨l,rfl⟩)

def track : Mor (P.tensor (simplex 1)) R where
  val x :=
    { app := fun t => (s.extend.val x).app (m := _) (tube (f.val x) t.1 t.2)
      natural := fun u t => (s.extend.val x).natural u (tube _ t.1 t.2) }
  natural a w t := s.extend.natural a w (tube _ t.1 t.2)

def hom (x : C.Obj) : Homotopy (g.val x) ((f.seq s.map).val x) where
  run u t := (s.track.val x).app (u,t)
  natural a u t := (s.track.val x).natural a (u,t)
  start u := s.agrees (v := (f.front.val x).app u) (.inl rfl)
  finish u := congrArg (s.extend.val x).app (roof u)

theorem relative (l : L x) (u : (P.obj x).obj n) (t : Arrow n 1) :
    (s.hom x).run u t = (g.val x).app u :=
  s.agrees (v := tube (f.val x) u t) (.inr ⟨l,rfl⟩)

theorem natural (a : C.hom x y) (w : W.has a) (u : (P.obj y).obj n) (t : Arrow n 1) :
    (s.hom x).run ((P.act a w).app u) t = (R.act a w).app ((s.hom y).run u t) :=
  s.track.natural a w (n := n) (u,t)

theorem edge : (P.maps R).edges.edge g.plain (f.seq s.map).plain :=
  ⟨s.track,Mor.ext fun x _ u => (s.hom x).start u.1,Mor.ext fun x _ u => (s.hom x).finish u.1⟩

end Solution
end Descent

end Positive
end WeakUnits.Theta
