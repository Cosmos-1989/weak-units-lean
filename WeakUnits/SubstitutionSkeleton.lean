module
public import WeakUnits.SubstitutionHeight
public import WeakUnits.GlobeHeight

@[expose] public section

/-! # Substitutions on lower-dimensional sections and their active lifts -/
namespace WeakUnits.Theta
open Site
namespace NerveStep
open Collapse Expansion
variable {n : Nat} {L H L' H' : SetPre (theta n)} {J J' : Type}
    {s : NerveStep L H J (topGlobe n).obj} {s' : NerveStep L' H' J' (topGlobe n).obj}
    {f : NatMap H H'} {l : NatMap L L'} {j : J → J'}
    {x y : (theta n).Obj} {r : H.obj (topGlobe n).obj}

def Pulls (l : NatMap L L') :=
  ∀ {x} (t : L.obj x), Cartesian (Support.thetaSystem n) l t

theorem Pulls.up (u : Pulls l) : Pulls (l.pull (Reduction.top n).r) := by
  intro x t y g a m e
  have v : (Support.thetaSystem n).active ((Reduction.top n).r.map g) := by
    rw [← (Reduction.top n).project_right]
    exact (GlobeFaces.lower_active _ _).mpr ((Support.thetaSystem _).active_mul a
      (active_of_split _ (Reduction.projection_split n y)))
  exact u _ _ v m e

theorem inc_inj {w : (theta n).Obj} (s : NerveStep L H J w) :
    Function.Injective (@s.inc.app x) := by
  intro a b h
  have v : s.start.inv.app a = s.start.inv.app b := Subtype.ext h
  exact (s.start.right _).symm.trans ((congrArg s.start.to.app v).trans (s.start.right _))

theorem old_iff (s : NerveStep L H J (topGlobe n).obj) (t : H.obj x) :
    s.old.has t ↔ ∃ u : L.obj x, s.inc.app u = t :=
  ⟨fun e => ⟨_,congrArg Subtype.val (s.start.left (x := x) ⟨t,e⟩)⟩,by
    rintro ⟨u,rfl⟩
    exact (s.start.inv.app u).property⟩

theorem Subst.on_base (a : s.Subst s' l j f) (t : L.obj x) :
    f.app (s.inc.app t) = s'.inc.app (l.app t) :=
  congrArg (fun p => NatMap.app p t) a.lower

theorem Subst.old (a : s.Subst s' l j f) {t : H.obj x} (e : s.old.has t) :
    s'.old.has (f.app t) := by
  obtain ⟨u,rfl⟩ := (s.old_iff _).mp e
  exact (s'.old_iff _).mpr ⟨_,(a.on_base u).symm⟩

def Detects (s : NerveStep L H J (topGlobe n).obj) :=
  ∀ {x} (t : H.obj x), s.old.has (total (X := H) t) → s.old.has t

theorem Detects.active (d : s.Detects) {u : H.obj y} {g : (theta n).hom x y}
    (a : (Support.thetaSystem n).active g) (e : s.old.has (H.res g u)) : s.old.has u :=
  d _ ((total_active (X := H) u a) ▸ s.old.stable ((topGlobe n).arrow x) e :
    s.old.has (total (X := H) u))
end NerveStep
end WeakUnits.Theta
