module
public import WeakUnits.FreeGeometry

@[expose] public section

/-! # Reduction on inert globes and detection of composites by proper presentations -/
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

theorem starts {t : H.obj x} (v : s.domain.has t) :
    Cartesian (Support.thetaSystem n) f t := by
  by_cases k : s.old.has t
  · exact a.cartesian_old D.detect E.detect u k
  exact a.cartesian_cell D.weights E.weights v k

theorem initial_nd {t : H.obj x} (v : s.domain.has t)
    (k : Nondegenerate (Support.thetaSystem n) H t) :
    Nondegenerate (Support.thetaSystem n) H' (f.app t) := by
  intro y g b m e
  obtain ⟨z,h,_⟩ := D.starts E a u v g (active_of_split _ b) m e
  exact k g b z h.1

theorem proper_nd (out : ¬ s.domain.has r)
    (ih : ∀ t, (D.weights.count t).lt (D.weights.count r) → ¬ s.domain.has t →
      ¬ s'.domain.has (f.app t))
    (q : (Fibre.proper H r).Obj) :
    Nondegenerate (Support.thetaSystem n) H' (f.app q.val.label) := by
  apply of_globes (thetaClosed n) (thetaCells n)
  intro g i h b
  rw [← f.natural]
  have k : Nondegenerate (Support.thetaSystem n) H (H.res i q.val.label) := by
    apply D.suitable.preserves ⟨r,out⟩ q.val
    have t : Nondegenerate (Support.thetaSystem n) (yo q.val.shape) (x := g)
        ((theta n).mul i ((theta n).unit _)) := restrict_inert (thetaClosed n) (thetaCells n)
      (factor_nd q.val.nd (H.ident q.val.label)) b
    rw [(theta n).right] at t
    exact fun {_} => t
  rcases Classical.em (s.domain.has (H.res i q.val.label)) with v|v
  · exact fun {_} => D.initial_nd E a u v k
  have m := top_of_tall n g (D.high _ (fun e => v (s.attachment.old _ e))) h
  have lt : (Support.thetaSystem n).size g < (Support.thetaSystem n).size q.val.shape := by
    apply Nat.lt_of_le_of_ne ((Support.thetaSystem n).le b)
    intro e
    exact q.property (((Support.thetaSystem n).rigid b e).1 ▸ h)
  have z := D.weights.decrease i q.val.label (q.val.outside D.weights out).1 q.val.nd b lt v
  subst g
  rw [q.val.over,total_self] at z
  exact fun {_} => E.nondegenerate _ (fun e => ih _ z v (s'.attachment.old _ e))

theorem fresh (r) (out : ¬ s.domain.has r) : ¬ s'.domain.has (f.app (x := (topGlobe n).obj) r) := by
  induction r using (InvImage.wf D.weights.count weight_wf).induction with
  | h r ih =>
    obtain ⟨q⟩ := Join.Covering.inhabited (D.suitable.conical ⟨r,out⟩)
    have high := D.high q.val.label (fun e =>
      (q.val.outside D.weights out).1 (s.attachment.old _ e))
    intro bad
    apply E.fresh_of_nd high q.property (D.proper_nd E a u out ih q)
    apply E.weights.detect
    unfold total
    rw [← f.natural]
    change s'.domain.has (f.app (total (X := H) q.val.label))
    rw [q.val.over]
    exact bad
end Geometry
end NerveStep
end WeakUnits.Theta
