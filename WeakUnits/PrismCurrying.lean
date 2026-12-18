module
public import WeakUnits.PrismInverse

@[expose] public section

/-! # A vertex-coloured homotopy factors through the marked prism -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

open Outer (ob arr tri one dom cod)
variable {Y Z : Pre (wreath C)}

namespace Sweep
variable (r : Sweep X Y)

def tensor (K : Simp) : Sweep (X.tensor K) (Y.tensor K) where
  run A p := ⟨fun x => ((r.run A p).app x.1,x.2),fun u x => Prod.ext ((r.run A p).natural u x.1) rfl⟩
  natural g p x := Prod.ext (r.natural g p x.1) rfl

def post (f : Transform Y T) : Sweep X T where
  run A p := (r.run A p).thenMap (f.val A)
  natural g p x := (congrArg (f.val _).app (r.natural g p x)).trans (f.natural g _)

def Receives (T : Pre (wreath C)) := ∃ W : Wide C, ∀ x,
  Outer.Invertible (Boundary.closed W.step T) x → (one T).saturation.has x

theorem receives {Y : Pre (theta (n+1))} (h : Outer.CompleteSegal Y) :
    Receives (C := theta n) Y :=
  ⟨site n,h.complete.first.contains⟩

theorem vertical (h : Receives Y) (p : Palette (susp C.pt)) (x : (ob X).obj m) :
    (one Y).saturation.has ((r.run _ p).app ((one X).app x)) := by
  obtain ⟨W,h⟩ := h
  apply (one Y).reflects (Arrow.pick 0)
  exact (congrArg (one Y).saturation.has (((one X).thenMap (r.run _ p)).natural _ x)).mp
    (h _ (r.inverse _ _ p))

def colour (t : Arrow m 1) : Vtx m → Fin 2 := Ordinal.atVertex t

def curry (h : Receives Y) : Transform X (object Y) where
  val S :=
    { app := fun x =>
        { val := fun f t _ => (r.run _ (colour t)).app ((X.act f).app x)
          natural := fun f t _ g => (congrArg (r.run _ (colour (g.outer.comp t))).app
            (X.comp g f x).symm).trans (r.natural g (colour t) _)
          marked := by
            intro f t u e
            have a := (congrArg (fun g => (X.act g).app x) (constant_iff f e)).trans
              (X.comp _ _ _).symm
            exact (congrArg (one Y).saturation.has (congrArg (r.run _ (colour t)).app a)).mpr
              (r.vertical h _ _) }
      natural := fun u x => Label.ext fun f t _ => ((X.act f).thenMap (r.run _ (colour t))).natural u x }
  natural g x := Label.ext fun f t _ => congrArg (r.run _ (colour t)).app (X.comp f g x)

theorem curry_end (h : Receives Y) (i : Fin 2) :
    (r.curry h).thenMap (view Y i) = r.side i :=
  Transform.ext fun A _ x => congrArg (r.run A (fun _ => i)).app (X.ident x)

end Sweep

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
