module
public import WeakUnits.TwinShapes

@[expose] public section

/-! # Intersecting the two columns with a simultaneous boundary face -/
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

abbrev spine (y : C.Obj) := cover (allColumns (panel y))

theorem column_in (j : Fin 2) : (spine y).has (column (panel y) j) :=
  contains_edge _ _ trivial

theorem through (f : Hom R (panel y)) (u : (spine y).has f) :
    ∃ (j : Fin 2) (a : Hom R (susp y)), mul a (column (panel y) j) = f := by
  rcases u with ⟨i,hi,rfl⟩|⟨j,x,e,_,a,rfl⟩
  · cases i with
    | zero =>
      exact ⟨0,mul ((wreath C).last R) (Strings.source _),
        (assoc _ _ _).trans (congrArg (mul _) (point_one rfl))⟩
    | succ i =>
      exact ⟨⟨i,hi⟩,mul ((wreath C).last R) (target _),
        (assoc _ _ _).trans (congrArg (mul _) (point_one rfl))⟩
  exact ⟨j,mul a (up e),(assoc _ _ _).trans (congrArg (mul a) (up_column _ _))⟩

theorem retract {s : Bool → C.hom x y} (r : C.hom y x)
    (h : ∀ i, C.mul (s i) r = C.unit x) (a : Hom R (susp y)) (j : Fin 2)
    (m : (fixed s).has (mul a (column (panel y) j))) :
    ∃ i, mul (mul (mul a (up r)) (up (s i))) (column (panel y) j) =
      mul a (column (panel y) j) := by
  obtain ⟨i,b,e⟩ := m
  refine ⟨i,?_⟩
  erw [assoc,col_square,← assoc,assoc a (up r),col_square,← assoc,← e,
    assoc b,col_split _ _ (h i),Theta.right]

theorem post {p : Label (spine y) (X.level m)} (a : Hom R (susp y)) (j : Fin 2)
    (u : (spine y).has (mul a (column (panel y) j))) :
    p.val _ u = (X.act a).app (p.val _ (column_in j)) :=
  p.natural _ _ (column_in _)

theorem col_value (q : Strip (X.level m) (panel y)) (j : Fin 2) :
    (q.chart (allColumns _)).label.val _ (column_in j) = q.col j :=
  ((q.chart _).col_val j (C.unit _) trivial).trans ((homs (X.level m)).ident _)
end
end Twin
end Positive
end WeakUnits.Theta
