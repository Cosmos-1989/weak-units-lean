module
public import WeakUnits.FibreRelations
public import WeakUnits.FibrantDensity
public import WeakUnits.CompositionWitnesses

@[expose] public section

/-! # The first three outer degrees of a relative Segal diagram -/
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

abbrev ob (X : Pre (wreath C)) := X.obj (pt C)
abbrev arr (X : Pre (wreath C)) := X.obj (susp C.pt)
abbrev tri (X : Pre (wreath C)) := X.obj (rep C.pt 2)

def dom (X : Pre (wreath C)) : Map (arr X) (ob X) := X.act (Strings.source C.pt)
def cod (X : Pre (wreath C)) : Map (arr X) (ob X) := X.act (Strings.target C.pt)
def one (X : Pre (wreath C)) : Map (ob X) (arr X) := X.act ((wreath C).last _)
def legMap (X : Pre (wreath C)) (s : Side) : Map (tri X) (arr X) := X.act (leg C.pt s)

theorem dom_one (a : (ob X).obj n) : (dom X).app ((one X).app a) = a :=
  idle_end (K := X.level n) a (Strings.source C.pt)

theorem cod_one (a : (ob X).obj n) : (cod X).app ((one X).app a) = a :=
  idle_end (K := X.level n) a (Strings.target C.pt)

theorem dom_out (u : (tri X).obj n) :
    (dom X).app ((legMap X .out).app u) = (dom X).app ((legMap X .fst).app u) :=
  by
    refine (X.comp _ _ u).trans (Eq.trans ?_ (X.comp _ _ u).symm)
    exact congrArg (fun f => (X.act f).app u) (point_one rfl)

theorem cod_out (u : (tri X).obj n) :
    (cod X).app ((legMap X .out).app u) = (cod X).app ((legMap X .snd).app u) :=
  by
    refine (X.comp _ _ u).trans (Eq.trans ?_ (X.comp _ _ u).symm)
    exact congrArg (fun f => (X.act f).app u) (point_one rfl)

theorem middle (u : (tri X).obj n) :
    (cod X).app ((legMap X .fst).app u) = (dom X).app ((legMap X .snd).app u) :=
  by
    refine (X.comp _ _ u).trans (Eq.trans ?_ (X.comp _ _ u).symm)
    exact congrArg (fun f => (X.act f).app u) (point_one rfl)

abbrev Tri (X : Pre (wreath C)) (a b c : (arr X).obj 0) := Triangle (X.level 0) C.pt a b c

theorem segment (u : (X.obj (rep C.pt n)).obj 0) (i j k) (l : i ≤ j) (r : j ≤ k) (z : k ≤ n) :
    Tri X (part (X.level 0) C.pt n u i j l (Nat.le_trans r z)) (part (X.level 0) C.pt n u j k r z)
      (part (X.level 0) C.pt n u i k (Nat.le_trans l r) z) := by
  let v := test (triangle i j k l r z) (allId C.pt n)
  exact ⟨(X.act v).app u,
    (part_adj (K := X.level 0) ((X.act v).app u) (0 : Fin 2)).symm.trans (part_res (K := X.level 0) u (allId C.pt n) (triangle i j k l r z)
      (i := 0) (j := 1) (by decide) (by decide)),
    (part_adj (K := X.level 0) ((X.act v).app u) (1 : Fin 2)).symm.trans (part_res (K := X.level 0) u (allId C.pt n) (triangle i j k l r z)
      (i := 1) (j := 2) (by decide) (by decide)),
    part_res (K := X.level 0) u (allId C.pt n) (triangle i j k l r z)
      (i := 0) (j := 2) (by decide) (by decide)⟩

end
end Outer

end Positive
end WeakUnits.Theta
