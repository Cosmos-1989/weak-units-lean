module
public import WeakUnits.SpineDiagrams

@[expose] public section

/-! # The Segal map is natural along interval legs, also when the inner map is not inert -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

theorem column_along {R : Shape C} {d : Hom R S} (e : Inert d.outer)
    {l : Fin R.len} (h : Cross d.outer l j) :
    mul (column R l) d = edge (X := S) j (d.inner l j h) := by
  refine Hom.ext (Arrow.ext fun k hk => ?_) ?_
  · exact (e _ _).trans ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + k) (pos e h).symm))
  intro i k u v
  obtain rfl := edge_unique j v
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (component (column R l) d (0 : Fin 1) l j (hit_edge _ _) h u).trans (C.left _)

theorem read_point {R : Shape C} (f : Hom R S) (w : W.step.has f)
    {k : Fin (R.len+1)} (e : atV f.outer k = i) (t : (P.obj S).obj n) :
    (atPoint P R k).app ((P.act f w).app t) = (atPoint P S i).app t := by
  subst i
  exact (P.comp (vertex R _ _) f (vertex_mem W _ _) w t).trans (by
    apply action
    exact vertex_mul _ _ _)

theorem read_column {R : Shape C} (f : Hom R S) (w : W.step.has f) (e : Inert f.outer)
    {k : Fin R.len} (h : Cross f.outer k j) (t : (P.obj S).obj n) :
    (atColumn P R k).app ((P.act f w).app t) =
      (P.act (up (f.inner k j h)) (up_mem (w.2 _ _ h))).app ((atColumn P S j).app t) := by
  refine (P.comp (column R k) f (column_mem W R k) w t).trans (Eq.trans ?_
    (P.comp (up (f.inner k j h)) (column S j) (up_mem (w.2 _ _ h)) (column_mem W S j) t).symm)
  apply action
  exact (column_along e h).trans (up_column j _).symm

variable (F : Index V W) (S : Shape C)

def readDiagram : Bar.Diagram.Base.Mor (intervalBase A F S) (barBase A F S) where
  map :=
    { val := readBars A
      natural := by
        intro a b n g t
        refine Record.ext (Record.ext (A.fixed _ _ t) (fun i => ?_)) (fun j => ?_)
        · exact read_point ((next F).map g.leg) ((next F).keep g.mem) (next_loc g i.property) t
        exact read_column ((next F).map g.leg) ((next F).keep g.mem) (consecutive_leg g)
          (next_col g j.property) t }
  comm _ := rfl

theorem split_intervals (h : ∀ m t, A.Spinal (block m (F.obj t))) :
    Pasting.TrivialFibration (readDiagram A F S).induce.map :=
  (readDiagram A F S).trivial (fun _ => read_trivial A (h _ _))

end
end Rect
end Positive
end WeakUnits.Theta
