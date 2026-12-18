module
public import WeakUnits.PaddedSlot

@[expose] public section

/-! # The complementary horizontal edge of each triangular tile -/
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

def pieces (R : Shape C) := splitAt R (Arrow.ident R.len) 1

theorem pieces_exact (k : SegalFibrant B₀.wreathSystem T) (h : 1 ≤ R.len) :
    Exact T (pieces R) (full _) := split_exact k _ ⟨1,h,rfl⟩

theorem still_iff {f : Hom A R} :
    (still p).has f ↔ (f.outer.comp p.outer).last = (f.outer.comp p.outer).first := Iff.rfl

theorem ends_image (p : Hom R (susp x)) {w : Hom (susp x) R}
    (h : mul w p = Theta.unit _) {z : Arrow m R.len} (l : ∀ i hi,
      z.atV i hi = w.outer.first ∨ z.atV i hi = w.outer.last) :
    (z.comp p.outer).comp w.outer = z := by
  have e : w.outer.comp p.outer = Arrow.ident 1 := congrArg Hom.outer h
  apply Arrow.ext
  intro i hi
  let g (a : Nat) (ha : a ≤ R.len) := w.outer.atV _ (p.outer.bound a ha)
  have v {a b} {ha : a ≤ R.len} {hb : b ≤ 1} (k : a = w.outer.atV b hb) :
      g a ha = a := by
    subst a
    have o : (w.outer.comp p.outer).atV b hb = b := congrArg (fun t => Arrow.atV t b hb) e
    exact congrArg (fun u : Fin 2 => w.outer.atV u.val (Nat.le_of_lt_succ u.isLt))
      (Fin.ext o : (⟨_,Nat.succ_le_succ ((w.outer.comp p.outer).bound b hb)⟩ : Fin 2) =
        ⟨b,Nat.succ_le_succ hb⟩)
  rcases l i hi with a|a
  · exact v a
  exact v a

theorem pieces_slot (hp : Padded p) {w : Hom (susp x) R} (hw : mul w p = Theta.unit _)
    (h : R.len = 2) (u : w.outer.last = w.outer.first + 1) :
    Slot (still p) (pieces R) w := by
  have wl := w.outer.last_le
  have s : w.outer.first ≤ 1 := by omega
  have r : 1 ≤ w.outer.last := by omega
  have a : p.outer.atV w.outer.first (w.outer.bound _ _) = 0 :=
    congrArg (fun t => Hom.outer t |>.first) hw
  have b : p.outer.atV w.outer.last (w.outer.bound _ _) = 1 :=
    congrArg (fun t => Hom.outer t |>.last) hw
  refine gives_slot hp hw (pieces R) ?_ ?_ ?_
  · intro A f g
    change f.outer.last ≤ 1 ∨ 1 ≤ f.outer.first
    apply Classical.byContradiction
    intro v
    have e := f.outer.last_le
    have q : f.outer.first ≤ w.outer.first := by omega
    have l : w.outer.last ≤ f.outer.last := by omega
    have x : (f.outer.comp p.outer).first ≤ p.outer.atV w.outer.first (w.outer.bound _ _) :=
      p.outer.mono _ _ _ _ q
    have y : p.outer.atV w.outer.last (w.outer.bound _ _) ≤ (f.outer.comp p.outer).last :=
      p.outer.mono _ _ _ _ l
    have := still_iff.mp g
    omega
  · change w.outer.last ≤ 1 ∨ 1 ≤ w.outer.first
    omega
  intro A f g k
  apply ends_image p hw
  intro i hi
  change f.outer.last ≤ 1 ∨ 1 ≤ f.outer.first at g
  have t := f.outer.high i hi
  have d := f.outer.low i hi
  have z := f.outer.last_le
  have c : (f.outer.comp p.outer).last ≠ (f.outer.comp p.outer).first := k
  have l : f.outer.last > w.outer.first := by
    apply Nat.lt_of_not_ge
    intro l
    have x : (f.outer.comp p.outer).last ≤ p.outer.atV w.outer.first (w.outer.bound _ _) :=
      p.outer.mono _ _ _ _ l
    have := (f.outer.comp p.outer).first_le
    omega
  have e : f.outer.first < w.outer.last := by
    apply Nat.lt_of_not_ge
    intro l
    have x : p.outer.atV w.outer.last (w.outer.bound _ _) ≤ (f.outer.comp p.outer).first :=
      p.outer.mono _ _ _ _ l
    have r : (f.outer.comp p.outer).last ≤ 1 := (f.outer.comp p.outer).last_le
    have := (f.outer.comp p.outer).first_le
    omega
  omega

end Square

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
