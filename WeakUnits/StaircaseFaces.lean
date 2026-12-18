module
public import WeakUnits.AdjoiningFace

@[expose] public section

/-! # Segal exactness for a time cut thickened by any number of padded faces -/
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

theorem portion_exact (k : SegalFibrant B₀.wreathSystem T)
    {p : Hom A S} (h : Padded p) (t : Arrow A.len m)
    (g : Survives p.outer J) (z : Keeps t J i) :
    Exact T (portion A t i J) (full _) := by
  suffices ∀ l, A.len ≤ l → Exact T (portion A t i J) (full _) from this _ (Nat.le_refl _)
  intro l
  induction l using Nat.strongRecOn generalizing A J with
  | ind l ih =>
    intro hl
    suffices ∀ r, (∀ j, j ≤ A.len → J j → j < r) →
        Exact T (portion A t i J) (full _) from this (A.len+1) fun _ a _ => Nat.lt_succ_of_le a
    intro r
    induction r generalizing J with
    | zero =>
      intro e
      have a : portion A t i J = splitAt A t i := by
        apply Part.ext
        intro E f
        refine ⟨?_,.inl⟩
        rintro (v|⟨j,h,d,_⟩)
        · exact v
        exact (Nat.not_lt_zero _ (e j h d)).elim
      obtain ⟨b,hb,s,_⟩ := z
      rw [a]
      exact split_exact k _ ⟨b,hb,s⟩
    | succ r ir =>
      intro e
      by_cases u : r ≤ A.len ∧ J r
      · have w {q : Nat} {a : Arrow A.len q} {b} (x : Keeps a J b) :
            Keeps a (without J r) b :=
          let ⟨c,hc,y,n⟩ := x
          ⟨c,hc,y,fun l => n l.1⟩
        have small := ir (J := without J r) (fun a ha => w (g a ha)) (w z)
          (fun j hj b => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e j hj b.1)) b.2)
        obtain ⟨E,s,lt,h',p',g',z'⟩ := deletion h u.1 u.2 t g z
        have step := face_step h' u.1 u.2
          (ih E.len (Nat.lt_of_lt_of_le lt hl) p' _ g' z' (Nat.le_refl _))
        exact Exact.cancel (cylinders_of_retracts (Moving.of_injective k.injective)) (top _) step small
      exact ir g z (fun j hj d => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e j hj d))
        (fun v => u (v ▸ And.intro hj d)))

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
