module
public import WeakUnits.HornReduction

@[expose] public section

/-! # Arbitrary outer horns among equivalences, with all vertical parameters -/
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

theorem horns (k : SegalFibrant B₀.wreathSystem T) (h : 2 ≤ n) (v : i ≤ n) :
    Can T (timePart (pt C) (horn n i)) (full _) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases y : 0 < i ∧ i < n+1
    · exact from_exact (inner_horn k _ y.1 y.2)
    by_cases l : n = 1
    · subst n
      rcases (show i = 0 ∨ i = 2 by omega) with rfl|rfl
      · exact triangles k (i := 0) (by decide)
      exact triangles k (i := 1) (by decide)
    have w : ∃ j, j ≤ n+1 ∧ i ≠ j ∧ (∃ r, r < j ∧ r ≠ i) ∧
        ∃ s, j < s ∧ s ≤ n+1 ∧ s ≠ i := by
      by_cases a : i = 0
      · exact ⟨2,by omega,by omega,⟨1,by omega,by omega⟩,⟨3,by omega,by omega,by omega⟩⟩
      exact ⟨1,by omega,by omega,⟨0,by omega,by omega⟩,⟨2,by omega,by omega,by omega⟩⟩
    obtain ⟨j,e,d,r,s⟩ := w
    obtain ⟨a,b,rfl⟩ := trim_onto e i v d
    exact Can.cancel k.injective
      (attach (step (pt C) e b) (fun _ => ih (by omega) b) (fun _ _ t => t))
      (from_exact (shell_exact k _ e r s)) (top _)

end Core

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
