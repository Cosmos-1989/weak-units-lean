module
public import WeakUnits.TwinMotion

@[expose] public section

/-! # The pair of moving columns forms one compatible Segal strip -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Twin
noncomputable section
open Pasting.Arc (atEnd Still)
open Boundary (under)
variable {S : Support C} {Z : Simp} {X : Pre (wreath C)}
  {A : Boundary (restrict W.step X) Z} {R : Shape C}

variable {s : Bool → C.hom x y} {r : C.hom y x} {a : (X.obj (panel x)).obj 0}
    {b : (X.obj (panel y)).obj 0} (bd : ∀ i, (X.act (bothCols (s i))).app b = a)
    (c : ∀ j : Fin 2, Motion (under X) s r ((X.act (column (panel x) j)).app a)
      ((X.act (column (panel y) j)).app b))

theorem col_act (f : C.hom x y) (j : Fin 2) (t : (X.obj (panel y)).obj m) :
    (X.act (up f)).app ((X.act (column (panel y) j)).app t) =
    (X.act (column (panel x) j)).app ((X.act (bothCols f)).app t) :=
  (X.comp _ _ _).trans ((congrArg (fun g => (X.act g).app t) (col_square _ _)).trans
    (X.comp _ _ _).symm)

theorem out_act (f : C.hom x y) (t : (X.obj (panel y)).obj m) :
    (X.act (up f)).app ((X.act (leg y .out)).app t) =
    (X.act (leg x .out)).app ((X.act (bothCols f)).app t) :=
  (X.comp _ _ _).trans ((congrArg (fun g => (X.act g).app t) (out_square _)).trans
    (X.comp _ _ _).symm)

theorem fit {K : SetPre (wreath C)} (f : C.hom x y)
    {u v : (homs K).obj y} (w : K.obj (panel x))
    (l : (homs K).res f u = (Strip.read K w).col (0 : Fin 2))
    (r : (homs K).res f v = (Strip.read K w).col (1 : Fin 2)) : dst K u = src K v :=
  (dst_res f u).symm.trans ((congrArg (dst K) l).trans
    (((Strip.read K w).right (0 : Fin 2)).trans (((Strip.read K w).left (1 : Fin 2)).symm.trans
      ((congrArg (src K) r.symm).trans (src_res f v)))))

include c in
theorem moving :
    ∃ q : Strip (X.level 1) (panel y), ∀ j : Fin 2,
      atEnd (X := X.obj (susp y)) (q.col j) 0 = (X.act (column (panel y) j)).app b ∧
      atEnd (X := X.obj (susp y)) (q.col j) 1 =
        (X.act (column (panel y) j)).app ((X.act (bothCols r)).app a) ∧
      ∀ i, (X.act (up (s i))).app (q.col j) =
        (X.obj (susp x)).constant ((X.act (column (panel x) j)).app a) 1 := by
  obtain ⟨u,l,w,z⟩ := c 0
  obtain ⟨v,d,h,t⟩ := c 1
  have k : dst (X.level 1) (x := y) u = src (X.level 1) (x := y) v :=
    fit (s false) (K := X.level 1) ((X.obj (panel x)).constant a 1)
      ((z false).trans ((X.act (column (panel x) (0 : Fin 2))).natural _ _).symm)
      ((t false).trans ((X.act (column (panel x) (1 : Fin 2))).natural _ _).symm)
  refine ⟨double k,?_⟩
  intro j
  have q : j = 0 ∨ j = 1 := by omega
  rcases q with rfl|rfl
  · exact ⟨l,w.trans (col_act r 0 a),z⟩
  exact ⟨d,h.trans (col_act r 1 a),t⟩
end
end Twin
end Positive
end WeakUnits.Theta
