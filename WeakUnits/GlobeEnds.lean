module
public import WeakUnits.BoundaryUnion

@[expose] public section

/-! # Restriction of a principal label to its two faces -/
namespace WeakUnits.Interval
open Theta Collapse
variable {C : Type} {A B : Category C}

theorem Chain.at_end (p : Chain A 1) (e : Bool) :
    A.src (p.res (m := 0) (Hom.outer (GlobeFaces.endMap e))).total =
      if e then A.dst p.total else A.src p.total := by
  cases e
  · exact p.total_src.symm
  exact p.total_dst.symm

theorem Stack.Label.at_end {T : Stack A B} (p : Label T (topGlobe 2).obj) (e : Bool) :
    A.src (p.pull ((GlobeFaces.highest 1).face e)).base.total =
      if e then A.dst p.base.total else A.src p.base.total := by
  let f : Hom ((Reduction.top 1).i.obj (topGlobe 1).obj) (topGlobe 2).obj :=
    (GlobeFaces.highest 1).face e
  let i := (0 : Fin 1)
  have q : (p.pull f).string i = ((p.string i).res (m := 0) (Hom.outer (GlobeFaces.endMap e))) :=
    p.inert_col (f := f) (Support.Ordinal.inert_id 1) (self i)
  change A.src ((p.pull f).base.edge i) = if e then A.dst (p.base.edge i) else A.src (p.base.edge i)
  erw [(p.pull f).base_edge i,p.base_edge i,q]
  exact Chain.at_end (p.string i) e

end WeakUnits.Interval

namespace WeakUnits.Rewriting.Strict3.Sheet
open Theta Collapse Interval Stack
variable {E : Type} {M : Strict3 E}

theorem at_end (p : M.Sheet (topGlobe 3).obj) (e : Bool) :
    M.s.app (p.pull ((GlobeFaces.highest 2).face e)).principal =
      if e then M.t.app p.principal else M.s.app p.principal := by
  let f : Hom ((Reduction.top 2).i.obj (topGlobe 2).obj) (topGlobe 3).obj :=
    (GlobeFaces.highest 2).face e
  let i := (0 : Fin 1)
  have q : (p.pull f).side i = Label.pull ((GlobeFaces.highest 1).face e) (p.side i) :=
    p.inert_col (f := f) (Support.Ordinal.inert_id 1) (self i)
  have r : (p.pull f).principal = ((p.pull f).side i).base.total := (p.pull f).down.base_edge i
  have t : p.principal = (p.side i).base.total := p.down.base_edge i
  change M.s.app (p.pull f).principal = _
  rw [r,t,q]
  exact Label.at_end (p.side i) e

end WeakUnits.Rewriting.Strict3.Sheet
