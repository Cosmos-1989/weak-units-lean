module
public import WeakUnits.TowerEmbeddings

@[expose] public section

/-! # Composite cells witnessed by a single binary diagram -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

inductive Side where
  | fst
  | snd
  | out

noncomputable def leg (x : C.Obj) : Side → Hom (susp x) (rep x 2)
  | .fst => column (rep x 2) (0 : Fin 2)
  | .snd => column (rep x 2) (1 : Fin 2)
  | .out => ray (allId x 2) 0 2 (Nat.zero_le _) (Nat.le_refl _)

def Triangle (K : SetPre (wreath C)) (x : C.Obj) (a b c : K.obj (susp x)) : Prop :=
  ∃ t : K.obj (rep x 2), K.res (leg x .fst) t = a ∧ K.res (leg x .snd) t = b ∧
    K.res (leg x .out) t = c

namespace Triangle
variable {a b c : K.obj (susp x)}

theorem value (h : Triangle K x a b c) (s : Spine K) :
    product s (x := x) a b = c := by
  obtain ⟨t,rfl,rfl,rfl⟩ := h
  exact (both (product s) (part_adj t (0 : Fin 2)).symm (part_adj t (1 : Fin 2)).symm).trans
    (product_eq s t)

theorem map (h : Triangle K x a b c) (f : NatMap K L) :
    Triangle L x (f.app a) (f.app b) (f.app c) := by
  obtain ⟨t,rfl,rfl,rfl⟩ := h
  exact ⟨f.app t,(f.natural _ _).symm,(f.natural _ _).symm,(f.natural _ _).symm⟩

theorem of_product {a b : (homs K).obj x} (s : Spine K) (h : dst K a = src K b) :
    Triangle K x a b (product s a b) :=
  ⟨s.build (double h),s.col (double h) (0 : Fin 2),s.col (double h) (1 : Fin 2),(product_span s h).symm⟩

theorem unique {r} (h : Triangle K x a b c) (g : Triangle K x a b r) (s : Spine K) :
    c = r := (h.value s).symm.trans (g.value s)

end Triangle

open Interval.Enriched

theorem pair_value {A : Interval.Enriched C} {p q : A.hom.obj x}
    (h : A.dst p = A.src q) :
    Triangle A.nerve x (arrowPanel A p) (arrowPanel A q) (arrowPanel A (A.mul p q)) :=
  ⟨pair h,arrow_one A (at_column A (pair h) (0 : Fin 2)),arrow_one A (at_column A (pair h) (1 : Fin 2)),
    arrow_one A (two_at (pair h))⟩

end WeakUnits.Theta.Strings
