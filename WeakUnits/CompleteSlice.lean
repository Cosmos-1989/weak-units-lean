module
public import WeakUnits.TransportArrows

@[expose] public section

/-! # Rezk's completeness condition on a union of fibres of a relative diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Transport
variable {Y : Pre (wreath C)} {R : Simp} {B : Boundary (restrict W.step Y) R}
    (p : Transform X Y)
    {f g : (arr X).obj 0}

open Pasting.Degeneracy (OverBase Square Full)
variable {S : Support C}

theorem vertical (h : B.Good S.wreathSystem) (k : Complete B) :
    OverBase (one Y) (dom Y) (B.proj (susp C.pt)) where
  split := dom_one
  vertical t := (h.allMaps _ _).trans (h.allMaps (Strings.source C.pt) t)
  kan := h.kan _
  test := k.test

theorem square : Square (arrows p) (objects p) (one Y) (dom Y) (one X) (dom X) :=
  ⟨fun _ => p.natural _ _,fun _ => p.natural _ _⟩

theorem complete (A : Boundary (restrict W.step X) Z) (h : B.Good S.wreathSystem) (k : Complete B)
    (w : Full (arrows p) (B.proj (susp C.pt))) : Complete A := by
  obtain ⟨t,u⟩ := Pasting.Degeneracy.test w (square p) (vertical h k)
  exact ⟨t,fun _ b => (u _).mpr (k.contains _ (invertible p B b))⟩

def underMap : Transform (under X) (under Y) :=
  ⟨fun x => p.val (susp x),fun v t => p.natural (up v) t⟩

theorem full_under (w : ∀ x, Full (p.val x) (B.proj x)) (x) :
    Full ((underMap p).val x) (B.suspended.proj x) :=
  ⟨(w _).mono,fun u v e => (w _).includeFibre u v (congrArg Boundary.Pair.key e)⟩
end Transport
end
end Outer

end Positive
end WeakUnits.Theta
