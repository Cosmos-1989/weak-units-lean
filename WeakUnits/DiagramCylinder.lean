module
public import WeakUnits.MapCylinderMaps
public import WeakUnits.EnrichedFibrancy

@[expose] public section

/-! # The mapping cylinder in a diagram category -/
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

def Weak (f : Mor P Q) := ∀ x, HEquiv (f.val x)

theorem Weak.local {f : Mor P Q} (e : f.Weak) (k : f.Monic) : f.Local :=
  fun x => Pasting.HEquiv.vertical (e x) (k x)

open Pasting.MappingCylinder

def tubeDiagram (f : Mor P Q) : Space W where
  obj x := cylinder (f.val x)
  act a h := push (P.act a h) (Q.act a h) (f.natural a h)
  ident := by
    rintro x n ⟨y|⟨z,t⟩⟩
    · exact congrArg (cap (f.val x)) (Q.ident y)
    exact congrArg (fun s => tube (f.val x) s t) (P.ident z)
  comp := by
    rintro x y z n a b h k ⟨t|⟨w,u⟩⟩
    · exact congrArg (cap (f.val x)) (Q.comp a b h k t)
    exact congrArg (fun s => tube (f.val x) s u) (P.comp a b h k w)

def front (f : Mor P Q) : Mor P f.tubeDiagram := ⟨fun x => start (f.val x),fun _ _ _ => rfl⟩
def back (f : Mor P Q) : Mor Q f.tubeDiagram := ⟨fun x => endMap (f.val x),fun _ _ _ => rfl⟩

def retract (f : Mor P Q) : Mor f.tubeDiagram Q where
  val x := project (f.val x)
  natural := by
    rintro x y n a h ⟨t|⟨w,u⟩⟩
    · rfl
    exact f.natural a h w

theorem factored (f : Mor P Q) : f.front.seq f.retract = f := rfl
theorem retracted (f : Mor P Q) : f.back.seq f.retract = Q.id := rfl
theorem front_mono (f : Mor P Q) : f.front.Monic := fun _ => one_start _
theorem back_mono (f : Mor P Q) : f.back.Monic := fun _ => one_end _
theorem Weak.front {f : Mor P Q} (h : f.Weak) : f.front.Weak := fun x => start_equiv (h x)
theorem back_weak (f : Mor P Q) : f.back.Weak := fun _ => end_equiv _

theorem into_equiv {f : Mor P Q} (h : f.Weak) (k : Strong R) :
    HEquiv (f.into R) := by
  have b : HEquiv (f.back.into R) := .of_trivial (k _ f.back_mono (f.back_weak.local f.back_mono))
  have r : HEquiv (f.retract.into R) := .cancel_right b
    (show HEquiv (Pasting.identity (Q.maps R)) from ⟨Pasting.identity _,.refl _,.refl _⟩)
  exact r.comp (.of_trivial (k _ f.front_mono (h.front.local f.front_mono)))

end Mor

end Positive
end WeakUnits.Theta
