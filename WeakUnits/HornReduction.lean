module
public import WeakUnits.OuterBase

@[expose] public section

/-! # Deleting one interior face of a time horn and recovering a lower-dimensional horn -/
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

def shell (m i j : Nat) : Sub (simplex m) where
  has t := ∃ b, b ≤ m ∧ b ≠ i ∧ b ≠ j ∧ misses t b
  stable f _ h :=
    let ⟨b,l,v,w,r⟩ := h
    ⟨b,l,v,w,fun _ h => r _ (f.bound _ h)⟩

theorem trace_shell (h : j ≤ n+1) (v : i ≤ n) (t : Arrow k n) :
    (shell (n+1) ((trim n j).atV i v) j).has (t.comp (trim n j)) ↔ (horn n i).has t := by
  constructor
  · rintro ⟨b,l,u,g,z⟩
    obtain ⟨s,r,rfl⟩ := trim_onto h b l g
    exact ⟨s,r,fun e => u (by subst s; rfl),(miss_comp (inc n j) r).mp z⟩
  rintro ⟨s,r,u,z⟩
  exact ⟨_,(trim n j).bound s r,fun e => u ((inc n j).mono e),
    evades _ _ _ _,(miss_comp (inc n j) r).mpr z⟩

def step (S : Shape C) (h : j ≤ n+1) (v : i ≤ n) :
    let a := (trim n j).atV i v
    Attachment (timePart S (shell (n+1) a j)) (timePart S (horn (n+1) a))
      (fun _ : Unit => board S n) (fun _ => timePart S (horn n i)) :=
  { atCell := fun _ => towards S (trim n j)
    old := fun _ ⟨b,l,u,_,t⟩ => ⟨b,l,u,t⟩
    land := fun _ g => ⟨j,h,Ne.symm (evades _ _ i v),fun _ ha => evades _ _ _ (g.2.bound _ ha)⟩
    boundary := fun _ g => trace_shell h v g.2
    cover := by
      rintro A g ⟨b,l,u,t⟩ e
      by_cases a : b = j
      · subst b
        obtain ⟨w,y⟩ := through h (v := g.2) t
        exact ⟨(),(g.1,w),Prod.ext rfl y⟩
      exact (e ⟨b,l,u,a,t⟩).elim
    separate := by
      rintro A ⟨⟩ ⟨⟩ f g _ _ e
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg (fun z : (board S (n+1)).obj A => z.1) e) ?_))
      apply Arrow.ext
      exact fun a ha => (inc n j).mono (hi := f.2.bound a ha) (hj := g.2.bound a ha)
        (congrArg (fun z : (board S (n+1)).obj A => z.2.atV a ha) e) }

theorem shell_exact (k : SegalFibrant B₀.wreathSystem T) (S : Shape C)
    (b : j ≤ m) (a : ∃ r, r < j ∧ r ≠ i) (c : ∃ s, j < s ∧ s ≤ m ∧ s ≠ i) :
    Exact T (timePart S (shell m i j)) (full _) := by
  have e : shell m i j = thick m j (fun t => t ≠ i ∧ t ≠ j) := by
    refine Pasting.Sub.ext fun f => ⟨?_,?_⟩
    · rintro ⟨l,w,u,v,p⟩
      exact .inr ⟨l,w,⟨u,v⟩,p⟩
    rintro ((h|h)|⟨l,w,⟨u,v⟩,p⟩)
    · obtain ⟨s,q,z,r⟩ := c
      exact ⟨s,z,r,Ne.symm (Nat.ne_of_lt q),fun t w => Nat.ne_of_lt
        (Nat.lt_of_le_of_lt (Nat.le_trans (f.high t w) h) q)⟩
    · obtain ⟨s,q,r⟩ := a
      exact ⟨s,by omega,r,Nat.ne_of_lt q,fun t w => Nat.ne_of_gt
        (Nat.lt_of_lt_of_le q (Nat.le_trans h (f.low t w)))⟩
    exact ⟨l,w,u,v,p⟩
  rw [e]
  exact thick_exact k S b (fun v => v.2 rfl)

end Core

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
