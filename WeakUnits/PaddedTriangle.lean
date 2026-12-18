module
public import WeakUnits.StraightSlot

@[expose] public section

/-! # Uniform-parameter triangles above a horizontal suspension -/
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

theorem test_edge (z : Arrow 2 1) {j : Side}
    (h : (leg x j).outer.comp z = Arrow.ident 1) :
    mul (leg x j) (Strings.test z (allId x 1)) = Theta.unit (susp x) := by
  have k : ∀ i a (u : i ≤ a) (v : a ≤ 2),
      (ray (allId x 2) i a u v).outer.comp z = Arrow.ident 1 →
      mul (ray (allId x 2) i a u v) (Strings.test z (allId x 1)) = Theta.unit (susp x) := by
    intro i a u v b
    have e : z.atV i (Nat.le_trans u v) = 0 := congrArg Arrow.first b
    have r : z.atV a v = 1 := congrArg Arrow.last b
    refine (ray_test (allId x 1) z (i := i) (j := a) (h := u) (k := v)).trans ?_
    exact (show ∀ l s (o : l ≤ s) (t : s ≤ 1), l = 0 → s = 1 →
      ray (allId x 1) l s o t = Theta.unit (susp x) from
      fun _ _ _ _ le re => by subst_vars; exact ray_self _) _ _ _ _ e r
  cases j with
  | out => exact k _ _ _ _ h
  | fst =>
    have e : leg x .fst = ray (allId x 2) 0 1 (by decide) (by simp [rep]) :=
      (ray_adjacent (allId x 2) (0 : Fin 2)).symm
    rw [e] at h ⊢
    exact k _ _ _ _ h
  | snd =>
    have e : leg x .snd = ray (allId x 2) 1 2 (by decide) (by simp [rep]) :=
      (ray_adjacent (allId x 2) (1 : Fin 2)).symm
    rw [e] at h ⊢
    exact k _ _ _ _ h

theorem vertical (hp : Padded p) {w : Hom (susp x) R} (h : (still p).has w) :
    ∃ e : Hom (susp C.pt) R, (still p).has e ∧ w = mul (up (C.last x)) e := by
  let u := (mul w p).outer
  let g := Strings.atVertex (X := susp x) (susp C.pt) u.first (u.bound _ _)
  have v : w.outer.comp p.outer = g.outer := congrArg Hom.outer (constant_iff (mul w p) h)
  obtain ⟨e,l,r⟩ := hp.cartesian (E := susp C.pt) w.outer g v
  refine ⟨e,?_,hp.cancel (show w.outer = e.outer from l.symm) ?_⟩
  · change (e.outer.comp p.outer).last = (e.outer.comp p.outer).first
    rw [l]
    exact h
  rw [constant_iff (mul w p) h,Theta.assoc,r]
  exact (before_vertex _ _ _).symm

theorem represent_triangle (hp : Padded p) (h : R.len = 2) :
    ∃ t : Hom (rep x 2) R, (∀ i hi, t.outer.atV i hi = i) ∧
      ∀ j, (mul (leg x j) t).outer.comp p.outer = Arrow.ident 1 →
        mul (mul (leg x j) t) p = Theta.unit (susp x) := by
  let a : Arrow 2 R.len :=
    ⟨fun i _ => i,fun _ hi => Nat.le_trans hi (Nat.le_of_eq h.symm),fun _ _ _ _ b => b⟩
  obtain ⟨t,l,r⟩ := hp.cartesian a (Strings.test (a.comp p.outer) (allId x 1)) rfl
  refine ⟨t,fun i hi => congrArg (fun q => Arrow.atV q i hi) l,?_⟩
  intro j v
  rw [Theta.assoc,r]
  apply test_edge
  rw [← l]
  exact v

end Square

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
