module
public import WeakUnits.CompositeFibres

@[expose] public section

/-! # Degenerate two-column panels at both the source and the target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

open Pasting.Cylinder (const)

def unit (a : (ob X).obj 0) : ((hom X a a).obj C.pt).obj 0 :=
  ⟨(one X).app a,(dom_one _).trans ((ob X).constant_zero a).symm,
    (cod_one _).trans ((ob X).constant_zero a).symm⟩

theorem unit_value (P : Pre C) (t : (P.obj x).obj n) :
    (input (byVertex (unit a) P) x).app t = idle (X.level n) x ((ob X).constant a n) := by
  have h : (X.act (up (C.last x))).app ((one X).app a) =
      (X.act ((wreath C).last (susp x))).app a :=
    (X.comp _ _ a).trans (congrArg (fun f => (X.act f).app a) ((wreath C).unique _))
  exact (congrArg (fun z => (X.obj (susp x)).constant z n) h).trans
    ((X.act ((wreath C).last (susp x))).natural _ _).symm

def twice (i : Fin 2) (x : C.Obj) : Hom (panel x) (susp x) :=
  Strings.test (triangle (n := 1) 0 i.val 1 (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)
    (Nat.le_refl _)) (allId x 1)

theorem twice_natural (i : Fin 2) (f : C.hom x y) :
    mul (twice i x) (up f) = mul (bothCols f) (twice i y) := by
  let u := (twice i x).outer
  refine (Rect.block_mul u (Arrow.ident 1) (C.unit x) f).symm.trans ?_
  refine Eq.trans ?_ (Rect.block_mul (Arrow.ident 2) u f (C.unit y))
  rw [C.left,C.right]
  rfl

theorem twice_first (i : Fin 2) (t : (X.obj (susp x)).obj n) :
    (X.act (leg x .fst)).app ((X.act (twice i x)).app t) =
      part (X.level n) x 1 t 0 i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt) :=
  (part_adj (K := X.level n) _ (0 : Fin 2)).symm.trans
    (part_res (K := X.level n) t (allId x 1) (twice i x).outer
      (i := 0) (j := 1) (by decide) (show 1 ≤ 2 by decide))

theorem twice_second (i : Fin 2) (t : (X.obj (susp x)).obj n) :
    (X.act (leg x .snd)).app ((X.act (twice i x)).app t) =
      part (X.level n) x 1 t i.val 1 (Nat.le_of_lt_succ i.isLt) (Nat.le_refl _) :=
  (part_adj (K := X.level n) _ (1 : Fin 2)).symm.trans
    (part_res (K := X.level n) t (allId x 1) (twice i x).outer
      (i := 1) (j := 2) (by decide) (Nat.le_refl 2))

theorem twice_out (i : Fin 2) (t : (X.obj (susp x)).obj n) :
    (X.act (leg x .out)).app ((X.act (twice i x)).app t) = t :=
  (part_res (K := X.level n) t (allId x 1) (twice i x).outer
    (i := 0) (j := 2) (by decide) (Nat.le_refl 2)).trans (part_single _)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
