module
public import WeakUnits.StrictCellExtension

@[expose] public section

/-! # Substitution in a free nerve is determined by the lower map and the new letters -/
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

abbrev FreeFor (s : NerveStep L H J w) (K : SetPre (theta n)) := UniqueOn K s.domain (full _)

theorem free (s : NerveStep L H J w) (k : StrictSegal (Support.thetaSystem n) K) :
    s.FreeFor K := DiscreteTarget.uniqueOn s.tested k

theorem FreeFor.raise (e : s.FreeFor K) :
    s.raise.FreeFor (K.pull (Reduction.top n).r) :=
  (Reduction.top n).unique_raise (e.transfer (Reduction.restricted (Reduction.inclusion n) K))

theorem free_ext (e : s.FreeFor K) {p q : NatMap H K} (l : s.inc.seq p = s.inc.seq q)
    (t : ∀ j, p.app (s.generator j) = q.app (s.generator j)) : p = q := by
  have eq := e.one p.label q.label (Label.ext fun r h => agree_domain l t r h)
  exact congrArg Label.flatten eq

theorem free_extend (e : s.FreeFor K) (g : s.Fits d a b) :
    ∃ p : NatMap H K, s.Extends a b p := by
  obtain ⟨p,h⟩ := e.onto (firstLabel g).onPart
  have v : s.domain.embed.seq p.flatten = firstLabel g :=
    NatMap.ext fun t => Label.at_eq h _ t.property
  refine ⟨p.flatten,(congrArg s.base.seq v).trans (base_label g),fun i => ?_⟩
  exact (congrArg NatMap.sectionAt ((congrArg (s.cell i).seq v).trans (labels g i))).trans
    (K.ident _)

abbrev Subst (s : NerveStep L H J w) (s' : NerveStep L' H' J' w)
    (l : NatMap L L') (j : J → J') (f : NatMap H H') :=
  s.Extends (l.seq s'.inc) (fun i => s'.generator (j i)) f

theorem substitute (e : s.FreeFor H') (l : NatMap L L') (j : J → J')
    (h : ∀ i u, l.app (s.side d i u) = s'.side d (j i) u) :
    ∃ f, s.Subst s' l j f :=
  free_extend e (d := d) ⟨fun i u =>
    (s'.on_generator d (j i) u).trans (congrArg s'.inc.app (h i u).symm)⟩

theorem Subst.unique {l : NatMap L L'} {j : J → J'} {p : NatMap H H'}
    (g : s.Subst s' l j f) (q : s.Subst s' l j p) (e : s.FreeFor H') :
    f = p :=
  free_ext e (g.lower.trans q.lower.symm) fun i => (g.top i).trans (q.top i).symm
end NerveStep
end WeakUnits.Theta
