module
public import WeakUnits.GridFiltration

@[expose] public section

/-! # Segal locality of a time cut after product with any wreath representable -/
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

theorem grid_exact (U : Part (board S m)) (h : ∀ P, Exact T (prior U P) (full _)) :
    Exact T U (full _) := by
  have start : layer U 0 = U := Part.ext fun _ =>
    ⟨fun t => t.elim id (fun ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim),.inl⟩
  rw [← start]
  refine Exact.union (layer U) (fun _ => top _) ?_ (fun r => (next U r).exact fun i => h i.val)
  rintro A ⟨f,t⟩ _
  exact ⟨_,.inr ⟨_,Nat.lt_succ_self _,Walk.covers f.outer t⟩⟩

def timePart (S : Shape C) (U : Pasting.Sub (simplex m)) : Part (board S m) where
  has x := U.has x.2
  stable f _ h := U.stable f.outer h

def timeCut (m i : Nat) : Pasting.Sub (simplex m) where
  has t := t.last ≤ i ∨ i ≤ t.first
  stable u v h := h.imp
    (fun g => Nat.le_trans (v.high _ (u.bound _ _)) g)
    (fun g => Nat.le_trans g (v.low _ (u.bound _ _)))

theorem product_cut (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (a : i ≤ m) :
    Exact T (timePart S (timeCut m i)) (full _) := by
  apply grid_exact
  intro P
  have b : Survives (P.proj S).outer P.Turn := by
    rw [P.horizontal]
    exact P.x_survives
  exact portion_exact k (P.padded S) P.y b (P.y_survives i a)

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
