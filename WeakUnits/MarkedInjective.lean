module
public import WeakUnits.MarkedFlow

@[expose] public section

/-! # Injectivity of the marked time diagram and of restriction to the spatial vertices -/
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

theorem factor (k : SegalFibrant B₀.wreathSystem T) {i : Transform X Y}
    (v : ∀ x, VerticalTest (i.val x)) {p : Transform X (core G T)} {q : Transform Y (obj G T)}
    (e : i.thenMap q = p.thenMap (incl G T)) :
    ∃ f : Transform Y (core G T), i.thenMap f = p ∧ f.thenMap (incl G T) = q := by
  have l (m) : ∀ {n} (t : (Y.obj m).obj n), (permitted G T m).has ((q.val m).app t) := by
    apply detect (v m) (closed k G m)
    rintro n _ ⟨t,rfl⟩
    exact (congrArg (permitted G T m).has (SmallObject.apply_eq e t)).mpr ((p.val m).app t).property
  exact ⟨⟨fun m => ⟨fun t => ⟨_,l m t⟩,fun u t => Subtype.ext ((q.val m).natural u t)⟩,
    fun u t => Subtype.ext (q.natural u t)⟩,
    Transform.ext fun _ _ t => Subtype.ext (SmallObject.apply_eq e t),rfl⟩

theorem fibrant (k : SegalFibrant B₀.wreathSystem T) (G : SetPre (wreath C)) :
    InjectiveFibrant (core G T) := by
  intro X Y i a v p
  obtain ⟨q,e⟩ := Flow.fibrant G k.injective i a v (p.thenMap (incl G T))
  obtain ⟨f,w,_⟩ := factor k v e
  exact ⟨f,w⟩

theorem injective (k : SegalFibrant B₀.wreathSystem T) (a : NatMap G H)
    (h : ∀ x, Function.Injective (@a.app x)) : Bisimplex.Injective (pull a T) := by
  intro X Y i b v p q e
  have eq : (p.thenMap (incl H T)).thenMap (atBase a T) = i.thenMap (q.thenMap (incl G T)) :=
    congrArg (fun r => Transform.thenMap r (incl G T)) e
  obtain ⟨r,m,u⟩ := Flow.injective a h k.injective i b v _ _ eq
  obtain ⟨f,w,l⟩ := factor k v m
  subst r
  exact ⟨f,w,Transform.ext fun _ _ t => Subtype.ext (SmallObject.apply_eq u t)⟩

abbrev restriction (S : Shape C) (T : Pre (wreath C)) := pull (points S) T

theorem vertex_injective (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) :
    Bisimplex.Injective (restriction S T) := injective k _ (point_mono _)

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
