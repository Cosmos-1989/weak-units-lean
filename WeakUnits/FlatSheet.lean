module
public import WeakUnits.EmptyStrings
public import WeakUnits.ChangeAlgebra

@[expose] public section

/-! # Contracting a sheet with only identity top cells -/
namespace WeakUnits.Rewriting.Strict3
open Theta Interval Stack
variable {E : Type} {M : Strict3 E} {X Y : Roof}

namespace Sheet

def Flat (p : M.Sheet X) (L : Length M.direct) :=
  ∀ i j, L.rank ((p.side i).string j).total = 0

theorem flat_block (p : M.Sheet X) (L : Length M.direct) (h : p.Flat L)
    {x : Stack.Board} (f : Enriched.Pick (S := theta 2) x X)
    (g : Enriched.Pick (S := theta 1) (OrdinalShape.std x.len) X.down) (i j a b)
    (v : ∀ t : Fin X.len, i ≤ t.val → t.val < j →
      Hom.outer (C := theta 1) (f t) = Hom.outer (C := Theta.base) (g t)) :
    (p.block (x := x) f i j a b).base = p.down.path (x := OrdinalShape.std x.len) g i j a b := by
  induction a with
  | refl =>
    rw [block_point,Inside.base_nil]
    exact (Label.path_point p.down g i b).symm
  | @step j a ih =>
    erw [block_mul p f i j (j+1) a (Nat.le_succ _) b,Inside.base_mul,
      ih (Nat.le_of_lt b) (fun t l k => v t l (Nat.lt_succ_of_lt k)),
      block_edge p f ⟨j,b⟩,Label.flat_base _ L (h ⟨j,b⟩),
      Label.path_mul _ g i j (j+1) a (Nat.le_succ _) b,Label.path_edge _ g ⟨j,b⟩,
      v ⟨j,b⟩ a (Nat.lt_succ_self _)]
    rfl

theorem flat_pull (p : M.Sheet Y) (L : Length M.direct) (h : p.Flat L) (f : Hom X Y) :
    (p.pull f).down = p.down.pull (Roof.project f) := by
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  change Fin X.len at i
  change ((p.pull f).side i).base = (p.down.pull (Roof.project f)).string i
  erw [pull_side,Label.res_string]
  apply flat_block p L h
  intro t u v
  rw [M.outside.picked f (i := i) (j := t) ⟨u,v⟩,
    M.high.stack.enriched.picked (Roof.project f) (i := i) (j := t) ⟨u,v⟩]
  rfl

noncomputable def project (p : M.Sheet X) : Label M.low.stack X.down := M.s.panel p.down

theorem project_pull (p : M.Sheet Y) (L : Length M.direct) (h : p.Flat L) (f : Hom X Y) :
    (p.pull f).project = p.project.pull (Roof.project f) := by
  unfold project
  rw [p.flat_pull L h,M.s.natural]

theorem flat_ext {p q : M.Sheet X} (L : Length M.direct) (h : p.Flat L) (k : q.Flat L)
    (e : p.project = q.project) : p = q := by
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  apply Label.flat_ext (p := p.side i) (q := q.side i) L (h i) (k i)
  have m : M.s.string (p.side i).base = M.s.string (q.side i).base :=
    congrArg (fun t : Label M.low.stack X.down => t.string i) e
  apply Chain.eq_edge
  · intro j
    have a : M.s.app ((p.side i).base.edge j) = M.s.app ((q.side i).base.edge j) :=
      congrArg (fun t => Chain.edge t j) m
    erw [(p.side i).base_edge j,(q.side i).base_edge j] at a ⊢
    exact Eq.trans ((L.zero _).mp (h i j))
      ((congrArg M.e.app a).trans (Eq.symm ((L.zero _).mp (k i j))))
  exact (M.s.src _).symm.trans
    ((congrArg (fun t => M.low.src (Chain.total t)) m).trans (M.s.src _))

end Sheet
end WeakUnits.Rewriting.Strict3
