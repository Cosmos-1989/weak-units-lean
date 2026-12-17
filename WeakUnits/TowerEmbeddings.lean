module
public import WeakUnits.StrictGlobular
public import WeakUnits.ChosenLayer

@[expose] public section

/-! # Canonical inclusion of each lower nerve into the ambient fixed-boundary nerve -/
namespace WeakUnits.Theta
open Site

theorem NerveStep.mono_inc {n} {L H : SetPre (theta n)} {I : Type} {z : (theta n).Obj}
    (s : NerveStep L H I z) {x} : Function.Injective (@s.inc.app x) := by
  intro a b h
  exact (s.start.right _).symm.trans ((congrArg s.start.to.app (Subtype.ext h)).trans
    (s.start.right _))

end WeakUnits.Theta

namespace WeakUnits.Rewriting.Construction.Tower
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)} (R : Tower X) {x : (theta 4).Obj}

noncomputable def project : Transform R.base.three.const X :=
  (Reduction.top 3).extend R.map

theorem atPoint (t : R.base.three.obj x) :
    (R.project.val x).app (m := 0) t = R.cubes.label.app t :=
  (congrArg (fun f : Transform R.base.three.const X => (f.val x).app (m := 0) t)
    R.cubes.recovers).trans ((X.obj x).constant_zero _)

noncomputable def emb₃ : NatMap R.base.three R.nerve := (height 4).lower R.project
noncomputable def emb₂ : NatMap R.base.two R.nerve := R.base.third.inc.seq R.emb₃
noncomputable def emb₁ : NatMap R.base.one R.nerve := R.base.second.inc.seq R.emb₂
noncomputable def emb₀ : NatMap R.base.zero R.nerve := R.base.first.inc.seq R.emb₁

theorem one₃ (h : (height 4).low x) : Function.Injective (@R.emb₃.app x) :=
  ((height 4).lower_bij R.project h).1

theorem one₂ (h : (height 4).low x) : Function.Injective (@R.emb₂.app x) :=
  fun _ _ e => R.base.third.mono_inc (R.one₃ h e)

theorem one₁ (h : (height 4).low x) : Function.Injective (@R.emb₁.app x) :=
  fun _ _ e => R.base.second.mono_inc (R.one₂ h e)

theorem one₀ (h : (height 4).low x) : Function.Injective (@R.emb₀.app x) :=
  fun _ _ e => R.base.first.mono_inc (R.one₁ h e)

theorem low₀ : (height 4).low disk₀ := fun i => Fin.elim0 i
theorem low₁ : (height 4).low disk₁ := fun _ i => Fin.elim0 i
theorem low₂ : (height 4).low disk₂ := fun _ _ i => Fin.elim0 i
theorem low₃ : (height 4).low disk₃ := fun _ _ _ i => Fin.elim0 i

theorem top_embedding (t : R.base.Globe₃) :
    R.lower.to.app t = R.emb₃.app (x := disk₃) t :=
  congrArg (R.emb₃.app (x := disk₃)) ((congrArg (fun g => R.base.nerve₃.res g t)
    disk₃_counit).trans (R.base.nerve₃.ident _))

theorem onto₃ (u : R.nerve.obj disk₃) : ∃ t, R.emb₃.app (x := disk₃) t = u :=
  ((height 4).lower_bij R.project low₃).2 u

end WeakUnits.Rewriting.Construction.Tower
