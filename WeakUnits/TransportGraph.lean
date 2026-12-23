module
public import WeakUnits.AdjustEdge

@[expose] public section

/-! # The graph of component transport computed by strict lifts of an edge -/
namespace WeakUnits.Pasting.Arc
open Cylinder (const)
open Track
variable {X Y Z W : Simp} {p : Map X Y} {q : Map Z W} {a b c d : X.obj 0}
  {u v : X.obj 1} {w : Y.obj 1} {A B : Type}

/-- Each component over the specified face contains the label of some cell.
The labels need not exhaust all vertices. -/
structure Covers (p : Map X Y) (z : Y.obj 0) (f : A → X.obj 0) : Prop where
  over : ∀ x, p.app (f x) = z
  onto : ∀ t, p.app t = z → ∃ x, Rel p t (f x)

def Separates (p : Map X Y) (f : A → X.obj 0) :=
  ∀ x y, Rel p (f x) (f y) → x = y

def Joins (p : Map X Y) (w : Y.obj 1) (a b : X.obj 0) : Prop :=
  ∃ t, atEnd t ⟨0,Nat.zero_lt_succ 1⟩ = a ∧ atEnd t ⟨1,Nat.lt_succ_self 1⟩ = b ∧ p.app t = w

namespace Joins

theorem left (h : Joins p w a b) : p.app a = atEnd w 0 := by
  obtain ⟨u,rfl,_,rfl⟩ := h
  exact natural p u 0

theorem right (h : Joins p w a b) : p.app b = atEnd w 1 := by
  obtain ⟨u,_,rfl,rfl⟩ := h
  exact natural p u 1

theorem transport (k : KanFibration p) (h : Joins p w a b) (m : Joins p w c d) :
    Rel p a c ↔ Rel p b d := by
  obtain ⟨u,rfl,rfl,e⟩ := h
  obtain ⟨v,rfl,rfl,g⟩ := m
  exact ⟨carry k (e.trans g.symm) 0 1,carry k (e.trans g.symm) 1 0⟩

theorem change (k : KanFibration p) (h : Joins p w a b) (l : Rel p a c) (r : Rel p b d) :
    Joins p w c d := by
  obtain ⟨u,rfl,rfl,rfl⟩ := h
  exact adjust k l r

theorem map (f : Map X Z) (g : Map Y W) (m : f.thenMap q = p.thenMap g)
    (h : Joins p w a b) : Joins q (g.app w) (f.app a) (f.app b) := by
  obtain ⟨u,rfl,rfl,rfl⟩ := h
  exact ⟨f.app u,(natural f u 0).symm,(natural f u 1).symm,
    congrArg (fun t : Map X W => t.app u) m⟩

theorem from_left (k : KanFibration p) (s : p.app a = atEnd w 0)
    {g : B → X.obj 0} (l : Covers p (atEnd w 1) g) :
    ∃ y, Joins p w a (g y) := by
  obtain ⟨u,rfl,rfl⟩ := lift k w 0 a s
  obtain ⟨y,r⟩ := l.onto _ (natural p u 1)
  exact ⟨y,adjust k (.refl _) r⟩

theorem from_right (k : KanFibration p) (s : p.app b = atEnd w 1)
    {f : A → X.obj 0} (l : Covers p (atEnd w 0) f) :
    ∃ x, Joins p w (f x) b := by
  obtain ⟨u,rfl,rfl⟩ := lift k w 1 b s
  obtain ⟨x,r⟩ := l.onto _ (natural p u 0)
  exact ⟨x,adjust k r (.refl _)⟩

end Joins

end WeakUnits.Pasting.Arc
