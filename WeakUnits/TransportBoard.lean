module
public import WeakUnits.ConditionalAttachment
public import WeakUnits.PaddedHorn

@[expose] public section

/-! # Marked grid extensions fixing all vertical columns over vertices -/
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

def side (m i : Nat) : Sub (simplex m) where
  has t := ∀ a h, t.atV a h = i
  stable f _ h _ ha := h _ (f.bound _ ha)

theorem constant {t : Arrow k m} (h : t.last = t.first) :
    ∀ a ha, t.atV a ha = t.first :=
  fun a ha => Nat.le_antisymm (Nat.le_trans (t.high a ha) (Nat.le_of_eq h)) (t.low a ha)

def rim (S : Shape C) (U : Sub (simplex m)) : Part (board S m) where
  has t := t.1.outer.last = t.1.outer.first ∨ U.has t.2
  stable f _ h := h.imp (fun e =>
    (constant e _ (f.outer.bound _ _)).trans (constant e _ (f.outer.bound _ _)).symm)
    (fun e => U.stable _ e)

theorem rim_eq (S : Shape C) (U : Sub (simplex m)) :
    rim S U = Flow.border (Flow.points S) U := by
  apply Part.ext
  intro A t
  refine ⟨?_,?_⟩
  · rintro (h|h)
    · exact .inr ⟨⟨t.1.outer.first,Nat.succ_le_succ (t.1.outer.bound _ _)⟩,(constant_iff _ h).symm⟩
    exact .inl h
  rintro (h|⟨i,h⟩)
  · exact .inr h
  exact .inl ((congrArg (fun g => Hom.outer g |>.last) h.symm).trans
    (congrArg (fun g => Hom.outer g |>.first) h))

def admits (G : Part (board S m)) (T : Pre (wreath C))
    (z : (Site.space G T).obj 0) :=
  ∀ (e : (board S m).obj (susp C.pt)) (h : G.has e),
    e.1.outer.last = e.1.outer.first → Outer.Invertible (ground T) (z.val e h)

def Can (T : Pre (wreath C)) (G H : Part (board S m)) := ExtendsAt T G H (admits G T)

def Contains (G : Part (board S m)) :=
  ∀ {A} (e : (board S m).obj A), e.1.outer.last = e.1.outer.first → G.has e

theorem rim_has (S : Shape C) (U : Sub (simplex m)) : Contains (rim S U) :=
  fun _ h => .inl h

theorem from_exact (h : Exact T G H) : Can T G H := h.extendsAt _

theorem Can.trans (g : Can T G H) (h : Can T H L) (r : Contains G) : Can T G L :=
  ExtendsAt.trans g h (fun _ u e _ z => u e (r e z) z)

theorem Can.after (g : Can T G H) (h : Exact T H L) : Can T G L := ExtendsAt.after g h

theorem Can.cancel (k : InjectiveFibrant T) (g : Can T G H) (h : Can T G L) (w : Below H L) :
    Can T H L :=
  ExtendsAt.cancel k w g h (fun _ m e u v => m e (Exists.choose g e u) v)

theorem Can.union (g : Can T (G.inter H) H) : Can T G (G.union H) :=
  ExtendsAt.union g (fun _ m e u v => m e u.1 v)

theorem attach {I : Type} {A : I → Shape C} {l : I → Nat}
    {B : ∀ i, Part (board (A i) (l i))}
    (d : Attachment G H (fun i => board (A i) (l i)) B)
    (k : ∀ i, Can T (B i) (full _))
    (h : ∀ i (u : (board (A i) (l i)).obj (susp C.pt)), u.1.outer.last = u.1.outer.first →
      ((d.atCell i).app u).1.outer.last = ((d.atCell i).app u).1.outer.first) : Can T G H :=
  d.conditional (fun i => admits (B i) T) k
    (fun i _ g e a b => g _ ((d.boundary i e).mpr a) (h i e b))

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
