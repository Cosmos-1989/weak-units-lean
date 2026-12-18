module
public import WeakUnits.DiskLifting

@[expose] public section

/-! # Recognition of the starting part on nondegenerate labelled shapes -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Collapse Expansion
variable {n : Nat} {L H L' H' : SetPre (theta n)} {J J' : Type}
    {s : NerveStep L H J (topGlobe n).obj} {s' : NerveStep L' H' J' (topGlobe n).obj}
    {f : NatMap H H'} {l : NatMap L L'} {j : J → J'}
    {x y : (theta n).Obj} {r : H.obj (topGlobe n).obj}

structure Geometry (s : NerveStep L H J (topGlobe n).obj) where
  strict : StrictSegal (Support.thetaSystem n) H
  detect : s.Detects
  weights : Weights s.domain
  suitable : Erasure.Suitable s.domain
  high : ∀ {x} (t : H.obj x), ¬ s.old.has t → Tall n x
  low : ∀ {x} (t : H.obj x), s.old.has t → Nondegenerate (Support.thetaSystem n) H t →
    (height n).low x
  nondegenerate : ∀ r, ¬ s.old.has r → Nondegenerate (Support.thetaSystem n) H
    (x := (topGlobe n).obj) r

theorem low_of_pull {L : SetPre (theta n)} {H : SetPre (theta (n+1))}
    (s : NerveStep (L.pull (Reduction.top n).r) H J (topGlobe (n+1)).obj)
    {x} (t : H.obj x) (h : s.old.has t) (k : Nondegenerate (Support.thetaSystem (n+1)) H t) :
    (height (n+1)).low x := by
  obtain ⟨a,rfl⟩ := (s.old_iff _).mp h
  let T := Reduction.top n
  have z : H.res (T.projection x)
      (s.inc.app (x := T.i.obj (T.r.obj x)) (L.res (T.counit _) a)) = s.inc.app a := by
    erw [← s.inc.natural]
    apply congrArg s.inc.app
    change L.res (T.r.map (T.projection x)) (L.res (T.counit _) a) = _
    erw [L.comp,T.triangle_r,L.ident]
  have m := Reduction.projection_split n x
  have e := ((thetaClosed _).rigid m (Nat.le_antisymm ((thetaClosed _).lower m) (k _ m _ z))).1
  exact e.symm ▸ Reduction.low_obj n (T.r.obj x)

theorem domain_globe {t : H.obj x} (h : s.domain.has t) (e : ¬ s.old.has t)
    (k : Nondegenerate (Support.thetaSystem n) H t) : (Support.thetaSystem n).globe x := by
  obtain ⟨i,g,rfl⟩ := s.attachment.cover _ h e
  have a : (Support.thetaSystem n).active g := Classical.byContradiction fun v =>
    e ((s.attachment.boundary _ _).mpr (((Support.thetaSystem n).proper_iff g).mpr v))
  have b := thetaGlobeSplit n _ (topGlobe n).globe a
  have l := k g b (s.generator i) ((s.attachment.atCell i).yoneda g)
  exact (((thetaClosed n).rigid b (Nat.le_antisymm ((thetaClosed n).lower b) l)).1).symm ▸
    (topGlobe n).globe

theorem Geometry.fresh_of_nd (D : s.Geometry) {t : H.obj x}
    (h : Tall n x) (ng : ¬ (Support.thetaSystem n).globe x)
    (k : Nondegenerate (Support.thetaSystem n) H t) : ¬ s.domain.has t :=
  fun a => ng (domain_globe a (fun b => (tall_iff _ _).mp h (D.low t b k)) k)
end NerveStep
end WeakUnits.Theta
