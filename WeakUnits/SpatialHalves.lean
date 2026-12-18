module
public import WeakUnits.SpatialCut

@[expose] public section

/-! # A cut product is the union of two subproducts over their common vertical edge -/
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

def offset (i : Nat) (b : Bool) := if b then i else 0
def size (S : Shape C) (i : Nat) (b : Bool) := if b then S.len-i else i

abbrev Pair (S : Shape C) (i : Nat) := ∀ b, Window S (offset i b) (size S i b)

theorem halves (B₀ : Support C) (h : i ≤ S.len) : Nonempty (Pair S i) := by
  have k (b) : offset i b + size S i b ≤ S.len := by
    cases b <;> simp [offset,size] <;> omega
  exact ⟨fun b => Classical.choice (window B₀ (k b))⟩

theorem within (p : Pair S i) (b) {A} (t : (board (p b).domain m).obj A) :
    (crossCut S m i).has (((p b).map m).app t) := by
    change (p b).arrow.outer.atV _ (t.1.outer.bound _ _) ≤ i ∨
      i ≤ (p b).arrow.outer.atV _ (t.1.outer.bound _ _)
    erw [(p b).offset,(p b).offset]
    have := (p b).width
    have := t.1.outer.last_le
    change offset i b + t.1.outer.last ≤ i ∨ i ≤ offset i b + t.1.outer.first
    cases b <;> simp [size,offset] at * <;> omega

def assembly (U : Sub (simplex m)) (p : Pair S i) :
    Attachment (startCut S U i) (crossCut S m i)
      (fun b => board (p b).domain m) (fun b => rim (p b).domain U) where
  atCell b := (p b).map m
  old _ h := h.2
  land b t := within p b t
  boundary b t := by
    have eq : ((p b).map m |>.app t).1.outer.last = ((p b).map m |>.app t).1.outer.first ↔
        t.1.outer.last = t.1.outer.first := by
      change (p b).arrow.outer.atV _ (t.1.outer.bound _ _) =
        (p b).arrow.outer.atV _ (t.1.outer.bound _ _) ↔ _
      erw [(p b).offset,(p b).offset]
      exact Nat.add_left_cancel_iff
    refine ⟨fun v => v.1.imp_left eq.mp,fun v => ⟨v.imp_left eq.mpr,within p b t⟩⟩
  cover := by
    rintro A ⟨f,t⟩ (h|h) _
    · obtain ⟨g,v⟩ := (p false).lift f (Nat.zero_le _) (by simpa [offset,size] using h)
      exact ⟨false,(g,t),Prod.ext v rfl⟩
    have l : f.outer.last ≤ i + (S.len - i) := by have := f.outer.last_le; omega
    obtain ⟨g,v⟩ := (p true).lift f h l
    exact ⟨true,(g,t),Prod.ext v rfl⟩
  separate := by
    intro A a b g f u _ z
    have eq : mul g.1 (p a).arrow = mul f.1 (p b).arrow := congrArg Prod.fst z
    have v : a = b := by
      have e : (p a).arrow.outer.atV _ (g.1.outer.bound 0 (Nat.zero_le _)) =
          (p b).arrow.outer.atV _ (f.1.outer.bound 0 (Nat.zero_le _)) :=
        congrArg (fun q => Hom.outer q |>.first) eq
      have d : (p a).arrow.outer.atV _ (g.1.outer.bound _ (Nat.le_refl _)) =
          (p b).arrow.outer.atV _ (f.1.outer.bound _ (Nat.le_refl _)) :=
        congrArg (fun q => Hom.outer q |>.last) eq
      erw [(p a).offset,(p b).offset] at e d
      change offset i a + g.1.outer.first = offset i b + f.1.outer.first at e
      change offset i a + g.1.outer.last = offset i b + f.1.outer.last at d
      have l : g.1.outer.last ≠ g.1.outer.first := fun h => u (.inl h)
      have := (p a).width
      have := (p b).width
      have := g.1.outer.last_le
      have := f.1.outer.last_le
      have := g.1.outer.first_le
      cases a <;> cases b <;> simp [size,offset] at * <;> omega
    subst b
    exact congrArg (Sigma.mk a) (Prod.ext ((p a).mono eq) (congrArg (fun t : (board S m).obj A => t.2) z))

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
