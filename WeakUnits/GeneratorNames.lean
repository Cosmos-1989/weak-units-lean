module
public import WeakUnits.CoordinateLifting
public import WeakUnits.FactorFreeMaps
public import WeakUnits.FreeEmbeddings
public import WeakUnits.SuccessiveSubstitutions

@[expose] public section

/-! # Reading maps of free skeleta from generator equations in the final nerve -/
namespace WeakUnits.Rewriting.FreeTower
open Theta Site Collapse GlobularTest NerveStep
open Computad
noncomputable section
variable {X Y Z : FreeTower}
structure Names (X Y : FreeTower) where
  vertex : X.O → Y.O
  edge : X.E → Y.E
  face : X.I → Y.I
  block : X.J → Y.J

/-- Only equations on the four sorts of generators in the final
nerve. There are no lower functors in the hypotheses. -/
structure Keeps (m : Names X Y) (f : NatMap X.T Y.T) : Prop where
  vertex : X.l.seq (X.m.seq (X.k.seq f)) =
    (discreteMap _ m.vertex).seq (Y.l.seq (Y.m.seq Y.k))
  edge : ∀ i, f.app (X.k.app (X.m.app (X.t i))) =
    Y.k.app (Y.m.app (Y.t (m.edge i)))
  face : ∀ i, f.app (X.k.app (X.s i)) = Y.k.app (Y.s (m.face i))
  block : ∀ i, f.app (X.u i) = Y.u (m.block i)

structure Stages (m : Names X Y) (f : NatMap X.T Y.T)
    (p : NatMap X.L Y.L) (q : NatMap X.H Y.H) : Prop where
  first : Respects X.l X.t Y.l Y.t (discreteMap _ m.vertex) p m.edge
  second : Respects X.m X.s Y.m Y.s p q m.face
  third : Respects X.k X.u Y.k Y.u q f m.block

variable {m : Names X Y} {f : NatMap X.T Y.T}

theorem Keeps.stages (h : Keeps m f) :
    ∃ p : NatMap X.L Y.L, ∃ q : NatMap X.H Y.H, Stages m f p q := by
  obtain ⟨p,u,d,_⟩ := X.paths.factor Y.paths.strict Y.space.strict
    (Y.m.seq Y.k) (fun e => Y.active₁₃.inject e) (X.m.seq (X.k.seq f))
    ((discreteMap _ m.vertex).seq Y.l) (fun i => Y.t (m.edge i)) h.vertex h.edge
  obtain ⟨q,v,w,_⟩ := X.plane.factor Y.plane.strict Y.space.strict
    Y.k (fun e => Y.active₃.inject e) (X.k.seq f) (p.seq Y.m) (fun i => Y.s (m.face i)) d.symm h.face
  exact ⟨p,q,u,v,w.symm,h.block⟩

theorem Stages.unique {p p' : NatMap X.L Y.L} {q q' : NatMap X.H Y.H}
    (h : Stages m f p q) (k : Stages m f p' q') : p = p' ∧ q = q' := by
  have eq : q = q' := NatMap.ext fun t => Y.active₃.inject
    (congrArg (fun a : NatMap X.H Y.T => a.app t) (h.third.1.symm.trans k.third.1))
  subst q'
  exact ⟨NatMap.ext fun t => Y.active₂.inject
    (congrArg (fun a : NatMap X.L Y.H => a.app t) (h.second.1.symm.trans k.second.1)),rfl⟩

end
end WeakUnits.Rewriting.FreeTower
