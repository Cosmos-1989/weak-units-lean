module
public import WeakUnits.TimeFaces

@[expose] public section

/-! # The product of an inner horn with a representable passes the Segal tests -/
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

theorem thick_exact (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (u : i ≤ n) (z : ¬ J i) :
    Exact T (timePart S (thick n i J)) (full _) := by
  induction n generalizing i J with
  | zero =>
    have a : timePart S (thick 0 i J) = full _ := by
      refine Part.ext fun f => ⟨fun _ => trivial,fun _ => .inl (.inl ?_)⟩
      exact Nat.le_trans f.2.last_le (Nat.zero_le _)
    rw [a]
    exact Exact.refl _ _
  | succ n ih =>
    suffices ∀ a, (∀ j, j ≤ n+1 → J j → j < a) →
        Exact T (timePart S (thick (n+1) i J)) (full _) from
      this _ (fun _ t _ => Nat.lt_succ_of_le t)
    intro a
    induction a generalizing J with
    | zero =>
      intro v
      have a : timePart S (thick (n+1) i J) = timePart S (timeCut _ i) := by
        refine Part.ext fun f => ⟨?_,.inl⟩
        rintro (h|⟨b,w,r,_⟩)
        · exact h
        exact (Nat.not_lt_zero _ (v _ w r)).elim
      rw [a]
      exact product_cut k _ u
    | succ j ir =>
      intro v
      by_cases g : j ≤ n+1 ∧ J j
      · have b := ir (J := without J j) (fun d => z d.1)
          (fun i w d => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (v _ w d.1)) d.2)
        obtain ⟨l,w,rfl⟩ := trim_onto g.1 i u (fun e => z (e.symm ▸ g.2))
        have e : ¬ traced (trim n j) J l := fun ⟨_,u⟩ => z u
        have a := (glueTime S J g.1 w).exact (T := T) (fun _ => ih w e)
        rw [enlarge_time _ g.1 g.2] at a
        exact Exact.cancel (cylinders_of_retracts (Moving.of_injective k.injective)) (top _) a b
      exact ir z (fun l w d => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (v l w d))
        (fun e => g (e ▸ And.intro w d)))

theorem inner_horn (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (l : 0 < i) (u : i < n) :
    Exact T (timePart S (Pasting.Horn.horn n i)) (full _) := by
  have a : Pasting.Horn.horn n i = thick n i (fun j => j ≠ i) := by
    refine Pasting.Sub.ext fun f => ⟨.inr,?_⟩
    rintro ((b|b)|h)
    · exact ⟨n,Nat.le_refl _,Nat.ne_of_gt u,fun t w => Nat.ne_of_lt
        (Nat.lt_of_le_of_lt (Nat.le_trans (f.high t w) b) u)⟩
    · exact ⟨0,Nat.zero_le _,Nat.ne_of_lt l,fun t w => Nat.ne_of_gt
        (Nat.lt_of_lt_of_le l (Nat.le_trans b (f.low t w)))⟩
    exact h
  rw [a]
  exact thick_exact k _ (Nat.le_of_lt u) (fun v => v rfl)

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
