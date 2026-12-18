module
public import WeakUnits.SubstitutionSkeleton

@[expose] public section

/-! # Active lifting on the old part and the effect on the attached disks -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Collapse Expansion
variable {n : Nat} {L H L' H' : SetPre (theta n)} {J J' : Type}
    {s : NerveStep L H J (topGlobe n).obj} {s' : NerveStep L' H' J' (topGlobe n).obj}
    {f : NatMap H H'} {l : NatMap L L'} {j : J → J'}
    {x y : (theta n).Obj} {r : H.obj (topGlobe n).obj}

theorem Subst.cartesian_old (a : s.Subst s' l j f) (d : s.Detects) (d' : s'.Detects)
    (u : Pulls l) {t : H.obj x} (e : s.old.has t) : Cartesian (Support.thetaSystem n) f t := by
  obtain ⟨c,rfl⟩ := (s.old_iff _).mp e
  intro y g ag b v
  have z := d'.active ag (v.symm ▸ a.old e : s'.old.has (H'.res g b))
  obtain ⟨q,rfl⟩ := (s'.old_iff _).mp z
  obtain ⟨m,⟨l₁,l₂⟩,one⟩ := u c g ag q (s'.inc_inj
    ((s'.inc.natural _ _).trans (v.trans (a.on_base _))))
  refine ⟨s.inc.app m,⟨(s.inc.natural _ _).symm.trans (congrArg _ l₁),
    (a.on_base _).trans (congrArg _ l₂)⟩,?_⟩
  intro t k
  obtain ⟨p,rfl⟩ := (s.old_iff t).mp (d.active ag (k.1.symm ▸ e : s.old.has (H.res g t)))
  exact congrArg _ (one p ⟨s.inc_inj ((s.inc.natural _ _).trans k.1),
    s'.inc_inj ((a.on_base _).symm.trans k.2)⟩)

theorem Subst.cell (a : s.Subst s' l j f) (i : J) (g : (theta n).hom x (topGlobe n).obj) :
    f.app ((s.attachment.atCell i).app g) = (s'.attachment.atCell (j i)).app g := by
  have c : H.res g (s.generator i) = _ := (s.attachment.atCell i).yoneda g
  rw [← c,f.natural,a.top]
  exact (s'.attachment.atCell _).yoneda _

theorem Subst.domain (a : s.Subst s' l j f) {t : H.obj x} (e : s.domain.has t) :
    s'.domain.has (f.app t) := by
  by_cases k : s.old.has t
  · exact s'.attachment.old _ (a.old k)
  obtain ⟨i,g,rfl⟩ := s.attachment.cover t e k
  erw [a.cell i g]
  exact s'.attachment.land _ _

theorem Subst.reflect_old (a : s.Subst s' l j f) {t : H.obj x} (e : s.domain.has t)
    (v : s'.old.has (f.app t)) : s.old.has t := by
  by_cases k : s.old.has t
  · exact k
  obtain ⟨i,g,rfl⟩ := s.attachment.cover t e k
  erw [a.cell i g] at v
  exact (s.attachment.boundary i g).mpr ((s'.attachment.boundary _ _).mp v)
end NerveStep
end WeakUnits.Theta
