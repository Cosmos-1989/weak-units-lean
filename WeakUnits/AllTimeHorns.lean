module
public import WeakUnits.PointTransport

@[expose] public section

/-! # Lifting along all time horns with prescribed equivalences at spatial vertices -/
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

theorem face_union (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (u : i ≤ n) (z : ¬ J i) :
    Can T (rim S (star n i J)) (full _) := by
  induction n generalizing i J with
  | zero =>
    have a : star 0 i J = side 0 i := by
      refine Pasting.Sub.ext fun f => ⟨fun _ b h => ?_,.inl⟩
      have := f.bound b h
      omega
    rw [a]
    exact point k S u
  | succ n ih =>
    suffices ∀ a, (∀ j, j ≤ n+1 → J j → j < a) →
        Can T (rim S (star (n+1) i J)) (full _) from
      this _ (fun _ t _ => Nat.lt_succ_of_le t)
    intro a
    induction a generalizing J with
    | zero =>
      intro v
      have a : star (n+1) i J = side _ i := by
        refine Pasting.Sub.ext fun _ => ⟨?_,.inl⟩
        rintro (h|⟨b,w,r,_⟩)
        · exact h
        exact (Nat.not_lt_zero _ (v _ w r)).elim
      rw [a]
      exact point k S u
    | succ j ir =>
      intro v
      by_cases g : j ≤ n+1 ∧ J j
      · have b := ir (J := without J j) (fun d => z d.1)
          (fun i w d => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (v _ w d.1)) d.2)
        obtain ⟨l,w,rfl⟩ := trim_onto g.1 i u (fun e => z (e.symm ▸ g.2))
        have e : ¬ traced (trim n j) J l := fun ⟨_,u⟩ => z u
        exact Can.cancel k.injective (add_face g.1 g.2 w (ih w e)) b (top _)
      exact ir z (fun l w d => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (v l w d))
        (fun e => g (e ▸ And.intro w d)))

theorem all_horns (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (l : 0 < m) (u : i ≤ m) :
    Can T (rim S (Pasting.Horn.horn m i)) (full _) := by
  have w : Pasting.Horn.horn m i = star m i (fun j => j ≠ i) := by
    refine Pasting.Sub.ext fun t => ⟨.inr,?_⟩
    rintro (h|h)
    · by_cases e : i = 0
      · exact ⟨1,l,by omega,fun a ha => by have := h a ha; omega⟩
      exact ⟨0,Nat.zero_le _,Ne.symm e,fun a ha => (h a ha).symm ▸ e⟩
    exact h
  rw [w]
  exact face_union k S u (fun h => h rfl)

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
