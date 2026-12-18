module
public import WeakUnits.PaddedTriangle

@[expose] public section

/-! # Outer horn extension for either location of the repeated vertex -/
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

namespace Square
open Outer.Action.Param (Sieve Slot)
open Repetition (ground)
open Pasting.Lifting (Qualified)
variable {p : Hom R (susp x)} {t : Hom (rep x 2) R}

def solves (p : Hom R (susp x)) (T : Pre (wreath C)) :=
  ∃ e : Hom (susp C.pt) R, ∃ h : (still p).has e, e.outer.last = e.outer.first + 1 ∧
    Qualified (Site.evaluate T (outerFace p)) (fun z =>
      Outer.Invertible (ground T) (z.val e (.inl h)))

theorem outer_filling (k : SegalFibrant B₀.wreathSystem T) (hp : Padded p) (h : R.len = 2) :
    solves p T := by
  obtain ⟨t,r,l⟩ := represent_triangle hp h
  have v : t.outer.atV 0 (by simp [rep]) = 0 := r 0 _
  have u : t.outer.atV 1 (by simp [rep]) = 1 := r 1 _
  have s : t.outer.atV 2 (by simp [rep]) = 2 := r 2 _
  have e : p.outer.atV _ (t.outer.bound 0 (by simp [rep])) = 0 := by
    have q := (Ordinal.active hp.onto).1
    exact (congrArg (fun i : Fin (R.len+1) => p.outer.atV i.val (Nat.le_of_lt_succ i.isLt))
      (Fin.ext v : (⟨_,Nat.succ_le_succ (t.outer.bound _ _)⟩ : Fin (R.len+1)) =
        ⟨0,Nat.succ_le_succ (Nat.zero_le _)⟩)).trans q
  have z : p.outer.atV _ (t.outer.bound 2 (by simp [rep])) = 1 := by
    have q := (Ordinal.active hp.onto).2
    exact (congrArg (fun i : Fin (R.len+1) => p.outer.atV i.val (Nat.le_of_lt_succ i.isLt))
      (Fin.ext (s.trans h.symm) : (⟨_,Nat.succ_le_succ (t.outer.bound _ _)⟩ : Fin (R.len+1)) =
        ⟨_,Nat.succ_le_succ (Nat.le_refl R.len)⟩)).trans q
  have d := diagonal_slot hp (l .out (arrow_ext e z)) h v s
  have y := pieces_exact (R := R) k (by omega)
  have w : p.outer.atV _ (t.outer.bound 1 (by simp [rep])) ≤ 1 := p.outer.bound _ _
  rcases (show p.outer.atV _ (t.outer.bound 1 (by simp [rep])) = 0 ∨
      p.outer.atV _ (t.outer.bound 1 (by simp [rep])) = 1 by omega) with a|a
  · have m := pieces_slot hp (l .snd (arrow_ext a z)) h (s.trans (congrArg (· + 1) u.symm))
    have g : (still p).has (mul (leg x .fst) t) := a.trans e.symm
    obtain ⟨b,gb,bv⟩ := vertical hp g
    have eq : (mul (leg x .fst) t).outer = b.outer := congrArg Hom.outer bv
    refine ⟨b,gb,?_,Outer.Action.Param.left_horn k gb m d bv y⟩
    rw [← eq]
    exact u.trans (congrArg (· + 1) v.symm)
  have m := pieces_slot hp (l .fst (arrow_ext e a)) h (u.trans (congrArg (· + 1) v.symm))
  have g : (still p).has (mul (leg x .snd) t) := z.trans a.symm
  obtain ⟨b,gb,bv⟩ := vertical hp g
  have eq : (mul (leg x .snd) t).outer = b.outer := congrArg Hom.outer bv
  refine ⟨b,gb,?_,Outer.Action.Param.right_horn k gb m d bv y⟩
  rw [← eq]
  exact s.trans (congrArg (· + 1) u.symm)

end Square

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
