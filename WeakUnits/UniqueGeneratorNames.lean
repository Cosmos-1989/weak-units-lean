module
public import WeakUnits.ReverseCoordinates
public import WeakUnits.CoordinateSubstitution

@[expose] public section

/-! # The four functions on generators are determined by the top action -/
namespace WeakUnits.Rewriting.FreeTower
open Theta Site Collapse GlobularTest NerveStep
open Computad
noncomputable section
variable {X Y Z : FreeTower}
variable {m n : Names X Y} {f g : NatMap X.T Y.T}
    {p : NatMap X.L Y.L} {q : NatMap X.H Y.H}
private theorem inject_cells {n : Nat} {A B K H : SetPre (theta n)} {J : Type} {z : (theta n).Obj}
    {s : NerveStep A B J z} {l : NatMap K H} {t : J → H.obj z} {e : SetIso K A}
    (p : StepComparison s l t e) : Function.Injective t := by
  intro i j a
  have h : s.generator i = s.generator j :=
    (p.onCell _).symm.trans ((congrArg p.target.to.app a).trans (p.onCell _))
  have u : ¬ ((Support.thetaSystem n).proper z).has ((theta n).unit z) :=
    fun k => ((Support.thetaSystem n).proper_iff _).mp k ((Support.thetaSystem n).active_id z)
  exact congrArg Sigma.fst (s.attachment.separate i j _ _ u u h)

theorem Keeps.unique_names (h : Keeps m f) (k : Keeps n f) : m = n := by
  have u : m.vertex = n.vertex := funext fun i => Y.active₀₃.inject (x := disk₀)
    (congrArg (fun v : NatMap (discrete (theta 4) X.O) Y.T => v.app (x := disk₀) i)
      (h.vertex.symm.trans k.vertex))
  have e : m.edge = n.edge := funext fun i =>
    inject_cells Y.pathsIso (Y.active₁₃.inject ((h.edge i).symm.trans (k.edge i)))
  have a : m.face = n.face := funext fun i =>
    inject_cells Y.planeIso (Y.active₃.inject ((h.face i).symm.trans (k.face i)))
  have b : m.block = n.block := funext fun i =>
    inject_cells Y.spaceIso ((h.block i).symm.trans (k.block i))
  cases m
  cases n
  cases u
  cases e
  cases a
  cases b
  rfl

theorem Stages.keeps (h : Stages m f p q) : Keeps m f where
  vertex := NatMap.ext fun i =>
    (h.third.old _).trans ((congrArg Y.k.app (h.second.old _)).trans
      (congrArg (Y.m.seq Y.k).app (h.first.old i)))
  edge i := (h.third.old _).trans ((congrArg Y.k.app (h.second.old _)).trans
    (congrArg (Y.m.seq Y.k).app (h.first.2 i)))
  face i := (h.third.old _).trans (congrArg Y.k.app (h.second.2 i))
  block := h.third.2

end
end WeakUnits.Rewriting.FreeTower
