module
public import WeakUnits.CompositionWitnesses
public import WeakUnits.BlockCounts

@[expose] public section

/-! # Three faces of a binary triangle in a wreath nerve -/
namespace WeakUnits.Rewriting
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Interval Interval.Enriched Interval.Stack Strict3
noncomputable section
variable {P : Rules} {Z : Three P} {D : Computad Z}

namespace Columns
variable {C : Cat} {A : Enriched C} {x : C.Obj}
    {p q t : A.Panel (susp x)}

theorem binary (u : Triangle A.nerve x p q t) :
    A.dst (arrowAt A p) = A.src (arrowAt A q) ∧
    arrowAt A t = A.mul (arrowAt A p) (arrowAt A q) := by
  obtain ⟨a,rfl,rfl,rfl⟩ := u
  have f := at_column A a (0 : Fin 2)
  have g := at_column A a (1 : Fin 2)
  exact ⟨(congrArg A.dst f).trans (((a.dst (0 : Fin 2)).trans (a.src (1 : Fin 2)).symm).trans
    (congrArg A.src g).symm),(two_at a).trans (both A.mul f.symm g.symm)⟩

theorem of_binary (h : A.dst (arrowAt A p) = A.src (arrowAt A q))
    (e : arrowAt A t = A.mul (arrowAt A p) (arrowAt A q)) :
    Triangle A.nerve x p q t :=
  ⟨pair h,arrow_one A (at_column A (pair h) (0 : Fin 2)),
    arrow_one A (at_column A (pair h) (1 : Fin 2)),arrow_one A ((two_at (pair h)).trans e.symm)⟩

/-- Forgetting the object labels commutes strictly with every
restriction. The object matching conditions are still used in
the source of this natural transformation. -/
def forget {E : Type} {G : Incidence E} (L : Boundary A G) : NatMap L.nerve A.nerve where
  app p := p.data
  natural _ _ := rfl

end Columns

namespace Strict3.Sheet
variable {E : Type} {M : Strict3 E} {p q t : M.Sheet (topGlobe 3).obj}

theorem first_column (p : M.Sheet (topGlobe 3).obj) :
    p.principal = (p.side (0 : Fin 1)).base.total :=
  p.down.base_edge (0 : Fin 1)

theorem horizontal (u : Triangle (C := theta 2) M.nerve (topGlobe 2).obj p q t) :
    t.principal = M.high.tensor p.principal q.principal := by
  have h := (Columns.binary (A := M.outside) u).2
  exact (first_column t).trans ((congrArg (fun s : M.Inside (topGlobe 2).obj => s.base.total)
    h).trans ((Inside.total_mul (p.side (0 : Fin 1)) (q.side (0 : Fin 1))).trans
      (both M.high.tensor (first_column p).symm (first_column q).symm)))

end Strict3.Sheet

end
end WeakUnits.Rewriting
