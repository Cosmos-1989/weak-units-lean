module
public import WeakUnits.AllTimeHorns

@[expose] public section

/-! # The two outer triangle horns of the space of equivalences -/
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

namespace Transport
open Square (pieces)
open Repetition (ground)
variable {U V : Sub (simplex m)} {G H L : Part (board S m)}

namespace Core
open Pasting.Horn (horn)

def projection (C : Cat) (i : Nat) (w : i ≤ 1) : Hom (horizontal C 2) (susp C.pt) where
  outer := triangle 0 i 1 (Nat.zero_le _) w (Nat.le_refl _)
  inner _ _ _ := C.unit _

theorem padded (C : Cat) (w : i ≤ 1) : Padded (projection C i w) := by
  refine ⟨⟨Ordinal.occurs_iff.mpr ?_,fun _ _ _ => .identity⟩,fun _ _ => rfl⟩
  intro a h
  change a ≤ 1 at h
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
  · exact ⟨0,Nat.zero_le _,rfl⟩
  exact ⟨2,Nat.le_refl _,rfl⟩

theorem avoids_last {t : Arrow m 2} : misses t 2 ↔ t.last ≤ 1 := by
  constructor
  · intro e
    have := e m (Nat.le_refl _)
    change t.last ≠ 2 at this
    have := t.last_le
    omega
  exact fun e a h => by have := t.high a h; omega

theorem avoids_first {t : Arrow m 2} : misses t 0 ↔ 1 ≤ t.first := by
  exact ⟨fun e => Nat.pos_of_ne_zero (e 0 (Nat.zero_le _)),
    fun e a h => Nat.ne_of_gt (Nat.le_trans e (t.low a h))⟩

theorem trace (C : Cat) {A : Shape C} (w : i ≤ 1) (g : Hom A (horizontal C 2)) :
    (horn 2 (i+i)).has g.outer ↔ (Square.outerFace (projection C i w)).has g := by
  let t := g.outer
  have l : t.last ≤ 2 := t.last_le
  have e := t.first_le
  have p : (Square.still (projection C i w)).has g ↔
      (i = 0 ∧ t.last ≤ 1 ∨ i = 1 ∧ 1 ≤ t.first ∨ t.first = t.last) := by
    change (if t.last = 0 then 0 else if t.last = 1 then i else 1) =
        (if t.first = 0 then 0 else if t.first = 1 then i else 1) ↔ _
    repeat' split
    all_goals omega
  constructor
  · rintro ⟨j,v,a,b⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact .inl (p.mpr (.inr (.inl ⟨by omega,avoids_first.mp b⟩)))
    · exact .inr b
    exact .inl (p.mpr (.inl ⟨by omega,avoids_last.mp b⟩))
  rintro (b|b)
  · rcases p.mp b with ⟨rfl,y⟩|⟨rfl,y⟩|y
    · exact ⟨2,by decide,by decide,avoids_last.mpr y⟩
    · exact ⟨0,by decide,by decide,avoids_first.mpr y⟩
    by_cases h : t.first = 1
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact ⟨2,by decide,by decide,avoids_last.mpr (show t.last ≤ 1 by omega)⟩
      exact ⟨0,by decide,by decide,avoids_first.mpr (show 1 ≤ t.first by omega)⟩
    exact ⟨1,by decide,by omega,fun a ha => fun z => h ((constant y.symm a ha).symm.trans z)⟩
  exact ⟨1,by decide,by omega,b⟩

def triangleCell (C : Cat) (w : i ≤ 1) :
    Attachment (timePart (pt C) (horn 2 (i+i))) (full _)
      (fun _ : Unit => yo (C := wreath C) (horizontal C 2))
      (fun _ => Square.outerFace (projection C i w)) where
  atCell _ := ⟨fun g => ((wreath C).last _,g.outer),fun _ _ => Prod.ext ((wreath C).unique _).symm rfl⟩
  old := top _
  land _ _ := trivial
  boundary _ g := trace C w g
  cover t _ _ := ⟨(),lift _ t.2,Prod.ext ((wreath C).unique t.1).symm rfl⟩
  separate _ _ _ _ _ _ e := congrArg (Sigma.mk ()) (horizontal_ext (congrArg Prod.snd e))

theorem triangles (k : SegalFibrant B₀.wreathSystem T) (w : i ≤ 1) :
    Can T (timePart (pt C) (horn 2 (i+i))) (full _) := by
  obtain ⟨e,a,_,z⟩ := Square.outer_filling k (padded C w) rfl
  exact (triangleCell C w).conditional
    (fun _ y => Outer.Invertible (ground T) (y.val e (.inl a)))
    (fun _ => of_evaluate z) (fun _ _ l => l _ (((triangleCell C w).boundary () e).mpr (.inl a)) rfl)

end Core

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
