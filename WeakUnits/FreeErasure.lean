module
public import WeakUnits.ReducedSubstitution

@[expose] public section

/-! # The unique active lifting theorem for arbitrary substitutions of generators -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Collapse Expansion
variable {n : Nat} {L H L' H' : SetPre (theta n)} {J J' : Type}
    {s : NerveStep L H J (topGlobe n).obj} {s' : NerveStep L' H' J' (topGlobe n).obj}
    {f : NatMap H H'} {l : NatMap L L'} {j : J → J'}
    {x y : (theta n).Obj} {r : H.obj (topGlobe n).obj}

namespace Geometry
variable (D : s.Geometry) (E : s'.Geometry) (a : s.Subst s' l j f) (u : Pulls l)

include D E a u

theorem detects_domain (t : H.obj x) : s'.domain.has (f.app t) ↔ s.domain.has t := by
  refine ⟨fun b => D.weights.detect t (Classical.byContradiction fun v => ?_),a.domain⟩
  apply D.fresh E a u _ v
  unfold total
  rw [f.natural]
  exact s'.domain.stable _ b

theorem detects_old (t : H.obj x) : s'.old.has (f.app t) ↔ s.old.has t :=
  ⟨fun h => a.reflect_old ((D.detects_domain E a u t).mp (s'.attachment.old _ h)) h,a.old⟩

theorem reduced : Reduced f := by
  intro x t h
  rcases Classical.em (s.domain.has t) with k|k
  · exact fun {_} => D.initial_nd E a u k h
  have v : ¬ s.old.has t := fun w => k (s.attachment.old _ w)
  rcases Classical.em ((Support.thetaSystem n).globe x) with g|g
  · obtain rfl := top_of_tall n x (D.high _ v) g
    exact fun {_} => E.nondegenerate _ (fun w => v ((D.detects_old E a u t).mp w))
  have r : ¬ s.domain.has (total (X := H) t) := fun e => k (D.weights.detect t e)
  exact fun {_} => D.proper_nd E a u r (fun t _ => D.fresh E a u t) ⟨⟨x,t,h,rfl⟩,g⟩

theorem stage : Stage s.domain f := by
  refine ⟨D.strict,E.strict,D.reduced E a u,?_,?_⟩
  · exact fun t h {_} => D.starts E a u h _ ((topGlobe n).active _)
  intro r h
  have k := D.fresh E a u r h
  exact ⟨D.nondegenerate _ (fun e => h (s.attachment.old _ e)),E.suitable.rigid ⟨_,k⟩,
    D.suitable.conical ⟨_,h⟩,E.suitable.conical ⟨_,k⟩⟩

theorem pulls : Pulls f := fun t => (D.stage E a u).cartesian D.weights t

def over (D : s.Geometry) (E : s'.Geometry) (a : s.Subst s' l j f) (u : Pulls l) :
    Erasure.Over s.domain E.weights :=
  ⟨f,D.detects_domain E a u,(D.stage E a u).on_totals D.weights⟩
end Geometry
end NerveStep
end WeakUnits.Theta
