module
public import WeakUnits.SumSchedule

@[expose] public section

/-! # Reading a top cut of a planar tensor in the two factors -/
namespace WeakUnits.Rewriting
open Cutting Words Line Orders Factorizations
variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E}
  {x y z : Line P.Edge} {l k : History P} {a b c f : Cell P}

def Plot.asPath (h : Plot d x p l y) : Path P := ⟨_,_,_,h.run⟩

theorem Plot.ofPath (h : Plot d x p l y) (m : a.Presents l) (e : a.src = read x) :
    a = Cell.ofPath h.asPath := by
  obtain ⟨_,rfl,rfl⟩ := m
  exact Cell.eq.mpr ⟨e,.refl _⟩

namespace Board
variable (A B : Board P) [DecidableEq A.Event] [DecidableEq B.Event]

theorem describe {u} (h : Split (top2 P) A.events a b u) :
    ∃ p q X l k, ∃ r : Plot A.tile A.input p l X, ∃ s : Plot A.tile X q k A.output,
      a = Cell.ofPath r.asPath ∧ b = Cell.ofPath s.asPath ∧
      Route (overlap A.tile) A.order (p ++ q) ∧ initial (p ++ q) p.length = u := by
  obtain ⟨⟨g,t⟩,v,l,k,⟨m,n⟩,a',b',rfl⟩ := h
  obtain ⟨X,p,q,rfl,r,s⟩ := n.split_steps
  have e : a.src = read A.input := (Cell.src_seq g).symm.trans (congrArg Cell.src t)
  have z := r.ofPath a' e
  exact ⟨_,_,_,_,_,r,s,z,s.ofPath b' (g.symm.trans (congrArg Cell.dst z)),m,
    by rw [r.length]⟩

omit [DecidableEq A.Event] [DecidableEq B.Event] in
theorem parallel_plot {p : List A.Event} {r : List B.Event}
    {y' : Line P.Edge} (h : Plot A.tile x p l y) (g : Plot B.tile z r k y')
    (eq : mass x = mass A.input) :
    Plot (A.tiles B) (x ++ z) (sumList p r) (h.asPath.tensor g.asPath).steps (y ++ y') :=
  (A.left_plot B h z).append (A.right_plot B g y (h.mass_eq.symm.trans eq))

theorem paired {u v} (h : Split (top2 P) A.events a b u) (g : Split (top2 P) B.events c f v) :
    Split (E := A.Event ⊕ B.Event) (top2 P) (A.tensor B).events
      (a.tensor c) (b.tensor f) (Sum.elim u v) := by
  obtain ⟨p,q,X,l,k,r,s,rfl,rfl,m,rfl⟩ := A.describe h
  obtain ⟨t,w,Y,l',k',r',s',rfl,rfl,n,rfl⟩ := B.describe g
  have e := A.parallel_plot B r r' rfl
  have d := A.parallel_plot B s s' r.mass_eq.symm
  have joint : (A.tensor B).events.run (sumList p t ++ sumList q w)
      ((r.asPath.tensor r'.asPath).steps ++ (s.asPath.tensor s'.asPath).steps) :=
    ⟨A.sum_route B m n,e.append d⟩
  have f := (A.tensor B).events.valid.mpr ⟨_,joint⟩
  have l := (r.asPath.tensor r'.asPath).runs
  have same : (Cell.ofPath (r.asPath.tensor r'.asPath)).dst =
      (Cell.ofPath (s.asPath.tensor s'.asPath)).src := rfl
  refine ⟨⟨same,?_⟩,_,_,_,joint,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,?_⟩
  · have eq := Cell.seq_mk _ _ same
    refine eq.trans (Cell.eq.mpr ⟨(read_append _ _).symm,?_⟩)
    exact (Cell.presents_iff.mp f).symm
  rw [← e.length,sum_initial]

end Board
end WeakUnits.Rewriting
