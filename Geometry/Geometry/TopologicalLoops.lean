module
public import Geometry.TransportCocycle
public import Geometry.DetectedEdges
public import Geometry.ConstantNerves
public import WeakUnits.LoopObstruction

@[expose] public section

/-! # Topologically trivial loops fix simplicial fibre components -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Holonomy

open Pasting.Arc (atEnd Rel fibre)
variable {p : Pasting.Map X Y} {Z : Pasting.Simp} {f : Pasting.Map Z Y}

open Fillers Bar.Diagram.Base

/-- A single basepoint suffices. Only loops through the given vertex
of the realization are tested. -/
def ZeroAt (f : Pasting.Map Z Y) (x : Z.obj 0) :=
  ∀ u : FundamentalGroup (space Z) (vertex Z x),
    FundamentalGroup.map (realize f).hom (vertex Z x) u = 1

theorem returns (k : KanFibration p) {x y : (Fork.obj p f).obj 0}
    (h : ZeroAt f x.snd) (e : x.snd = y.snd)
    (r : (Fork.obj p f).cls x = (Fork.obj p f).cls y) : Rel p x.fst y.fst := by
  let d := frames k x.fst
  obtain ⟨g,t,c⟩ := zigzag (p := p) (f := f) (d.cocycle k) d.tag (d.along k)
    (x := x) (y := y) (Quotient.exact r)
  rw [← e] at t
  have one := t.closed (fun u => by rw [Loops.comp,h u,map_one])
  rw [one] at c
  exact d.faithful rfl (y.meet.trans ((congrArg f.app e.symm).trans x.meet.symm)) c

theorem fixed (k : KanFibration p) (x : (Fork.obj p f).obj 0) (h : ZeroAt f x.snd) :
    FixedByLoops (Fork.last p f) x := by
  intro y e r
  let q := Fork.last p f
  let a := q.app x
  let u : (fibre q a).toSimp.obj 0 := ⟨x,(Z.constant_zero a).symm⟩
  let v : (fibre q a).toSimp.obj 0 := ⟨y,e.trans (Z.constant_zero a).symm⟩
  apply Arc.from_fibre (v := u) (w := v)
  apply HEquiv.one (MappingPath.first_equiv a)
  exact Arc.to_fibre (returns k h e.symm r)

theorem trivial_action (k : KanFibration p) (h : ∀ x, ZeroAt f x) :
    TrivialAction p f := fun x _ e l => returns k (h x.snd) e l

theorem null_loops (k : KanObject Y) {x : Z.obj 0} (h : ZeroAt f x) :
    NullLoops f x := fixed (finish_kan k _) (resting f x) h

end Holonomy

end
end WeakUnits.Geometry
