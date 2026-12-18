module
public import WeakUnits.TwoIntervals

@[expose] public section

/-! # Transport from any prescribed time and restriction to faces containing it -/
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

theorem point (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (w : i ≤ m) :
    Can T (rim S (side m i)) (full _) := by
  induction m generalizing i with
  | zero =>
    have e : rim S (side 0 i) = full _ :=
      Part.ext fun t => ⟨fun _ => trivial,fun _ => .inr (fun a h => by have := t.2.bound a h; omega)⟩
    rw [e]
    exact from_exact (Exact.refl _ _)
  | succ m ih =>
    have l : 1 ≤ m+1 := Nat.succ_le_succ (Nat.zero_le _)
    suffices Can T (rim S (side (m+1) i)) (rim S (timeCut (m+1) 1)) from
      this.trans (cut k l) (rim_has _ _)
    cases i with
    | zero =>
      exact (first_period k).trans (add_late (ih (Nat.zero_le _))) (rim_has _ _)
    | succ i =>
      exact (second_period (ih (Nat.le_of_succ_le_succ w))).trans (add_early k) (rim_has _ _)

def star (m i : Nat) (J : Nat → Prop) : Sub (simplex m) where
  has t := (side m i).has t ∨ ∃ j, j ≤ m ∧ J j ∧ misses t j
  stable f _ h := h.imp (fun z => (side m i).stable f z)
    (fun ⟨a,g,w,u⟩ => ⟨a,g,w,fun b hb => u _ (f.bound b hb)⟩)

theorem trace_star (h : j ≤ n+1) (v : i ≤ n) (t : Arrow k n) :
    (star (n+1) ((trim n j).atV i v) (without J j)).has (t.comp (trim n j)) ↔
      (star n i (traced (trim n j) J)).has t := by
  let f := trim n j
  refine or_congr ⟨fun e a ha => (inc n j).mono (hi := t.bound a ha) (e a ha),fun e a ha => ?_⟩ ⟨?_,?_⟩
  · exact congrArg (fun k : Vtx n => f.atV k.val (Nat.le_of_lt_succ k.isLt))
      (Fin.ext (e a ha) : (⟨_,Nat.succ_le_succ (t.bound a ha)⟩ : Vtx n) =
        ⟨i,Nat.succ_le_succ v⟩)
  · rintro ⟨a,l,⟨u,g⟩,z⟩
    obtain ⟨s,r,rfl⟩ := trim_onto h a l g
    exact ⟨s,r,⟨r,u⟩,(miss_comp (inc n j) r).mp z⟩
  rintro ⟨s,r,⟨_,u⟩,z⟩
  exact ⟨_,f.bound s r,⟨u,evades _ _ _ _⟩,(miss_comp (inc n j) r).mpr z⟩

theorem add_face (h : j ≤ n+1) (u : J j) (v : i ≤ n)
    (e : Can T (rim S (star n i (traced (trim n j) J))) (full _)) :
    Can T (rim S (star (n+1) ((trim n j).atV i v) (without J j)))
      (rim S (star (n+1) ((trim n j).atV i v) J)) := by
  refine add (inc n j) (fun _ r => r.imp_right fun ⟨b,l,w,t⟩ => ⟨b,l,w.1,t⟩)
    (fun t => .inr ⟨j,h,u,fun a ha => evades _ _ _ (t.bound a ha)⟩)
    (trace_star h v) ?_ e
  rintro k t (g|⟨b,l,w,m⟩) z
  · exact (z (.inl g)).elim
  by_cases a : b = j
  · subst b
    exact through h m
  exact (z (.inr ⟨b,l,⟨w,a⟩,m⟩)).elim

end Transport

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
