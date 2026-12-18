module
public import WeakUnits.ComputadGeometry

@[expose] public section

/-! # Composition of free substitutions and discrete base change -/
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

variable {L'' H'' : SetPre (theta n)} {J'' : Type} {s'' : NerveStep L'' H'' J'' w}
    {l : NatMap L L'} {l' : NatMap L' L''} {v : NatMap H' H''} {j : J → J'} {j' : J' → J''}

theorem Subst.seq (u : s.Subst s' l j f) (t : s'.Subst s'' l' j' v) :
    s.Subst s'' (l.seq l') (j' ∘ j) (f.seq v) :=
  ⟨(congrArg (fun q => NatMap.seq q v) u.lower).trans (congrArg l.seq t.lower),
    fun i => (congrArg v.app (u.top i)).trans (t.top _)⟩

def reflMap {C : Cat} (P : SetPre C) : NatMap P P := ⟨id,fun _ _ => rfl⟩

theorem Subst.refl (s : NerveStep L H J w) :
    s.Subst s (reflMap _) id (reflMap _) := ⟨rfl,fun _ => rfl⟩

def discreteMap (C : Cat) {B D : Type} (v : B → D) :
    NatMap (discrete C B) (discrete C D) := ⟨v,fun _ _ => rfl⟩

theorem pulls_discrete {B D : Type} (v : B → D) :
    Pulls (discreteMap (theta n) v) :=
  by
    intro x t y g a b e
    exact ⟨t,⟨rfl,e.symm⟩,fun _ h => h.1⟩

theorem Subst.lower_map (a : s.Subst s' l j f) {x} (t : L.obj x) :
    f.app (s.inc.app t) = s'.inc.app (l.app t) :=
  congrArg (fun p => NatMap.app p t) a.lower
end NerveStep
end WeakUnits.Theta
