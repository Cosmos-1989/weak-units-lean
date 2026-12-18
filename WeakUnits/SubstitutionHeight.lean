module
public import WeakUnits.LowerSubstitution

@[expose] public section

/-! # Raising and lowering maps of generators along the truncation adjunction -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Cellular
variable {n : Nat} {K L H K' L' H' : SetPre (theta n)} {I J J' : Type} {w z : (theta n).Obj}
    {s : NerveStep L H J w} {s' : NerveStep L' H' J' w}
    {d : GlobeFaces (Support.thetaSystem n) z w} {P : Shapes (theta n) I}
    {a : NatMap L K} {b : J → K.obj w} {a' : NatMap L' K'} {b' : J' → K'.obj w}
    {g : s.Fits d a b} {g' : s'.Fits d a' b'}
    {R : Layers s.domain P} {Q : Layers s'.domain P} {U : Fillers P K} {V : Fillers P K'}
    {f : NatMap H H'} {u : NatMap K K'}

variable {l : NatMap L L'} {j : J → J'}

theorem raise_generator (s : NerveStep L H J w) (i : J) :
    s.raise.generator i = H.res ((Reduction.top n).counit w) (s.generator i) :=
  ((s.attachment.atCell i).yoneda _).symm

theorem Subst.raise (a : s.Subst s' l j f) :
    s.raise.Subst s'.raise (l.pull (Reduction.top n).r) j (f.pull (Reduction.top n).r) := by
  refine ⟨congrArg (fun p => NatMap.pull p (Reduction.top n).r) a.lower,fun i => ?_⟩
  rw [raise_generator,raise_generator]
  exact (f.natural _ _).trans (congrArg _ (a.top i))

theorem Subst.lowered (a : s.raise.Subst s'.raise (l.pull (Reduction.top n).r) j
    (f.pull (Reduction.top n).r)) : s.Subst s' l j f := by
  refine ⟨Reduction.pull_injective (Reduction.inclusion n) a.lower,fun i => ?_⟩
  have h := a.top i
  rw [raise_generator,raise_generator] at h
  let e := Reduction.restricted (Reduction.inclusion n) H'
  have q : e.to.app (f.app (s.generator i)) = e.to.app (s'.generator (j i)) :=
    (f.natural _ _).symm.trans h
  exact (e.left _).symm.trans ((congrArg e.inv.app q).trans (e.left _))

theorem Subst.down {p : NatMap (H.pull (Reduction.top n).r) (H'.pull (Reduction.top n).r)}
    (a : s.raise.Subst s'.raise (l.pull (Reduction.top n).r) j p) :
    s.Subst s' l j (Reduction.descend (Reduction.inclusion n) p) := by
  apply Subst.lowered
  rw [Reduction.pull_descend]
  exact a
end NerveStep
end WeakUnits.Theta
