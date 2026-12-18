module
public import WeakUnits.CoreHorns
public import WeakUnits.InvertibleProduct
public import WeakUnits.VerticalComponents

@[expose] public section

/-! # The diagram of time-dependent labels with all time edges invertible -/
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

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

def run (g : G.obj (pt C)) (v : Arrow 1 m) : Map ((obj G T).obj m) (arr T) where
  app z := z.val (G.res ((wreath C).last (susp C.pt)) g,v) trivial
  natural _ _ := rfl

def permitted (G : SetPre (wreath C)) (T : Pre (wreath C)) (m) :
    Sub ((obj G T).obj m) where
  has z := ∀ (g : G.obj (pt C)) (v : Arrow 1 m) (u : Arrow 0 _),
    Invertible (ground T) ((arr T).act u ((run g v).app z))
  stable f _ h g v u := (congrArg (Invertible (ground T)) ((arr T).comp u f _)).mpr (h g v _)

theorem closed (k : SegalFibrant B₀.wreathSystem T) (G : SetPre (wreath C)) (m) :
    Closed (permitted G T m) := by
  have a := Boundary.good k (outer C)
  intro n b p q e h g v u
  let r := run (T := T) g v
  have y : (arr T).cls ((arr T).act (Arrow.pick 0) (r.app p)) =
      (arr T).cls ((arr T).act u (r.app q)) := by
    rw [← (arr T).quotient_zero,← (arr T).quotient_zero,(arr T).quotient.natural,
      (arr T).quotient.natural,r.quotient_natural,r.quotient_natural,e]
    rfl
  exact (Invertible.components (A := ground T) (a.spinal _) (a.endpoints C.pt) y).mp (h _ _ _)

def core (G : SetPre (wreath C)) (T : Pre (wreath C)) : Pre delta where
  obj m := (permitted G T m).toSimp
  act f := ⟨fun z => ⟨((obj G T).act f).app z.val,fun g v u => z.property g (v.comp f) u⟩,
    fun _ _ => rfl⟩
  ident _ := rfl
  comp _ _ _ := rfl

def incl (G : SetPre (wreath C)) (T : Pre (wreath C)) : Transform (core G T) (obj G T) :=
  ⟨fun m => (permitted G T m).incl,fun _ _ => rfl⟩

theorem pres (a : NatMap G H) (T : Pre (wreath C)) {z : ((obj H T).obj m).obj n}
    (p : (permitted H T m).has z) : (permitted G T m).has (((atBase a T).val m).app z) := by
  intro g v u
  have e : (((atBase a T).val m).app z).val (G.res ((wreath C).last (susp C.pt)) g,v) trivial =
      (run (T := T) (a.app g) v).app z :=
    z.congr _ _ (Prod.ext (a.natural _ g) rfl)
  exact (congrArg (fun y => Invertible (ground T) ((arr T).act u y)) e).mpr (p _ _ _)

def pull (a : NatMap G H) (T : Pre (wreath C)) : Transform (core H T) (core G T) where
  val _ := ⟨fun z => ⟨_,pres a T z.property⟩,fun _ _ => rfl⟩
  natural _ _ := rfl

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
