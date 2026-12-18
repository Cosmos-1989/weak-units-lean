module
public import WeakUnits.TwinStrip

@[expose] public section

/-! # Binary composition preserves identity components in every inner direction -/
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

include bd c in
theorem composite (g : A.Good S.wreathSystem) (bds : ∀ i, S.inert (s i))
    (h : ∀ i, C.mul (s i) r = C.unit x) :
    Motion (under X) s r ((X.act (leg x .out)).app a) ((X.act (leg y .out)).app b) := by
  obtain ⟨q,v⟩ := moving c
  let p := (q.chart (allColumns _)).label
  let e (i : Fin 2) := if i.val = 0 then b else (X.act (bothCols r)).app a
  have ends (j i : Fin 2) : atEnd (p.val _ (column_in j)) i =
      (X.act (column (panel y) j)).app (e i) := by
    refine (congrArg (fun t => atEnd t i) (col_value q j)).trans ?_
    have l : i = 0 ∨ i = 1 := by omega
    rcases l with rfl|rfl
    · exact (v j).1
    exact (v j).2.1
  have stat (j : Fin 2) i : (X.act (up (s i))).app (p.val _ (column_in j)) =
      (X.obj (susp x)).constant ((X.act (up (s i))).app
        ((X.act (column (panel y) j)).app (e 0))) 1 := by
    refine (congrArg (X.act _).app (col_value q j)).trans (((v j).2.2 i).trans ?_)
    exact congrArg (fun t => (X.obj (susp x)).constant t 1)
      ((congrArg (X.act _).app (bd i).symm).trans (col_act _ _ b).symm)
  have t (j i) : (X.act (bothCols (s j))).app (e i) = (X.act (bothCols (s j))).app (e 0) := by
    have l : i = 0 ∨ i = 1 := by omega
    rcases l with rfl|rfl
    · rfl
    exact (X.comp _ _ _).trans ((congrArg (fun f => (X.act f).app a)
      (col_split _ _ (h j))).trans ((X.ident a).trans (bd j).symm))
  obtain ⟨u,l,m⟩ := fill ends stat t g bds h
  let w := X.act (leg y .out)
  refine ⟨w.app u,(Pasting.Arc.natural w u 0).symm.trans (congrArg w.app (l 0)),
    (Pasting.Arc.natural w u 1).symm.trans ((congrArg w.app (l 1)).trans
      (out_act r a).symm),?_⟩
  intro j
  refine (out_act (s j) u).trans ((congrArg (X.act _).app (m j)).trans ?_)
  exact ((X.act (leg x .out)).natural _ _).trans
    (congrArg (fun z => (X.obj (susp x)).constant ((X.act (leg x .out)).app z) 1) (bd j))
end
end Twin
end Positive
end WeakUnits.Theta
