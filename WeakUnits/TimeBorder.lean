module
public import WeakUnits.TimeSections

@[expose] public section

/-! # Relative grid lifting with a prescribed part of the spatial variable -/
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

def border (a : NatMap G H) (U : Pasting.Sub (simplex m)) : Part (times H m) where
  has t := U.has t.2 ∨ ∃ g, a.app g = t.1
  stable f _ h := h.imp (fun u => U.stable f.outer u)
    (fun ⟨g,v⟩ => ⟨_,(a.natural f g).trans (congrArg (H.res f) v)⟩)

def borderCell (w : ∀ x, Function.Injective (@a.app x)) (U : Pasting.Sub (simplex m)) :
    Attachment (strip H U) (border a U) (fun _ : Unit => times G m) (fun _ => strip G U) where
  atCell _ := base a m
  old _ u := .inl u
  land _ t := .inr ⟨t.1,rfl⟩
  boundary _ _ := Iff.rfl
  cover := by
    intro A t h e
    obtain ⟨g,v⟩ := Or.resolve_left h e
    exact ⟨(),(g,t.2),Prod.ext v rfl⟩
  separate := by
    rintro A ⟨⟩ ⟨⟩ f g _ _ h
    have u : f = g := Prod.ext (w A (congrArg (fun v : (times H m).obj A => v.1) h))
      (congrArg (fun v : (times H m).obj A => v.2) h)
    subst g
    rfl

theorem relative (w : ∀ x, Function.Injective (@a.app x)) (k : InjectiveFibrant T)
    (g : Exact T (strip G U) (full _)) (h : Exact T (strip H U) (full _)) :
    Exact T (border a U) (full _) :=
  Exact.cancel (cylinders_of_retracts (Moving.of_injective k)) (top _)
    ((borderCell w U).exact (fun _ => g)) h

theorem lifts (w : ∀ x, Function.Injective (@a.app x))
    (v : Pasting.Below U (Pasting.full _)) (e : Exact T (border a U) (full _)) (n : Nat) :
    Pasting.Lifts (rowMap (atBase a T) n) v := by
  intro p q h
  let b : Label (full (times G m)) (T.level n) := decode q
  have z : (borderCell w U).Agrees (decode p) (fun _ => b) := by
    rintro A ⟨⟩ t l
    exact Label.at_eq (Pasting.val_eq h t.2 l) (t.1,Arrow.ident _) trivial
  obtain ⟨r,⟨c,d⟩,_⟩ := (borderCell w U).pushout _ _ z
  have s : TrivialFibration (select T e.choose) := e.select_trivial
  obtain ⟨l⟩ := s.contracts
  let y := l.sectionMap.app r
  have u : y.restr e.choose = r := l.right _
  have left : y.restr (top (strip H U)) = decode p :=
    (congrArg (fun m => Label.restr m (borderCell w U).old) u).trans c
  have right : along (base a m) y = b :=
    Label.ext fun t _ => (Label.at_eq u _ ((borderCell w U).land () t)).trans (d () t)
  exact ⟨encode (U := Pasting.full _) y,(congrArg encode left).trans (encode_decode p),
    (congrArg (encode (U := Pasting.full _)) right).trans (encode_decode q)⟩

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
