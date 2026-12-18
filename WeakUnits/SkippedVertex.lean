module
public import WeakUnits.PaddedShape
public import WeakUnits.FaceContraction

@[expose] public section

/-! # Deleting one ordinal vertex and restricting the remaining faces -/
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

def trim (n j : Nat) : Arrow n (n+1) where
  atV a _ := if a < j then a else a+1
  bound _ _ := by split <;> omega
  mono _ _ _ _ _ := by split <;> split <;> omega

theorem inc (n j : Nat) : Increasing (trim n j) := by
  intro a b ha hb h
  simp only [trim]
  split <;> split <;> omega

theorem evades (n j) : misses (trim n j) j := by
  intro a ha
  simp only [trim]
  split <;> omega

theorem through {v : Arrow m (n+1)} (e : j ≤ n+1) (h : misses v j) :
    ∃ w : Arrow m n, w.comp (trim n j) = v := by
  let w : Arrow m n := {
    atV := fun a ha => if v.atV a ha < j then v.atV a ha else v.atV a ha - 1
    bound := by
      intro a ha
      have := v.bound a ha
      split <;> omega
    mono := by
      intro a b ha hb ab
      have := v.mono _ _ ha hb ab
      split <;> split <;> omega }
  refine ⟨w,Arrow.ext fun a ha => ?_⟩
  have := h a ha
  simp only [Arrow.comp,trim,w]
  split <;> (try split) <;> omega

def traced (p : Arrow k n) (J : Nat → Prop) (i : Nat) := ∃ h, J (p.atV i h)

theorem miss_comp {p : Arrow k n} (a : Increasing p) {v : Arrow m k} (l : i ≤ k) :
    misses (v.comp p) (p.atV i l) ↔ misses v i := by
  refine ⟨fun h b hb e => ?_,fun h b hb e => h b hb (a.mono e)⟩
  apply h b hb
  subst i
  rfl

def Keeps (p : Arrow n m) (J : Nat → Prop) (i : Nat) :=
  ∃ b h, p.atV b h = i ∧ ¬ J b

theorem kept {p : Arrow (n+1) m} (e : j ≤ n+1) (d : J j) (h : Keeps p J i) :
    Keeps ((trim n j).comp p) (traced (trim n j) J) i := by
  obtain ⟨b,w,hb,u⟩ := h
  have ne : b ≠ j := fun v => u (v.symm ▸ d)
  have a : ∃ k hk, (trim n j).atV k hk = b := by
    refine ⟨if b < j then b else b-1,by split <;> omega,?_⟩
    simp only [trim]
    split <;> (try split) <;> omega
  obtain ⟨k,hk,rfl⟩ := a
  exact ⟨k,hk,hb,fun ⟨_,z⟩ => u z⟩

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
