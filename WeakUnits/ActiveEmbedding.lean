module
public import WeakUnits.FibreChange
public import WeakUnits.SubstitutionSkeleton

@[expose] public section

/-! # Subpresheaves closed under the extension of active maps -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
variable {n : Nat} {A B C : SetPre (theta n)} {m : NatMap A B} {k : NatMap B C}

structure ActiveEmbedding (m : NatMap A B) : Prop where
  inject : ∀ {x}, Function.Injective (@m.app x)
  extend : ∀ {x y} (f : (theta n).hom x y), (Support.thetaSystem n).active f →
    ∀ (b : B.obj y), (∃ a, m.app a = B.res f b) → ∃ a, m.app a = b

namespace ActiveEmbedding
variable (e : ActiveEmbedding m)

theorem seq (e : ActiveEmbedding m) (d : ActiveEmbedding k) : ActiveEmbedding (m.seq k) where
  inject := fun h => e.inject (d.inject h)
  extend := by
    rintro x y f u c ⟨a,h⟩
    obtain ⟨b,rfl⟩ := d.extend f u c ⟨m.app a,h⟩
    obtain ⟨w,rfl⟩ := e.extend f u b ⟨a,d.inject (h.trans (k.natural f b).symm)⟩
    exact ⟨w,rfl⟩

include e in
theorem pulls : NerveStep.Pulls m := by
  intro x a y f u b h
  obtain ⟨w,rfl⟩ := e.extend f u b ⟨a,h.symm⟩
  exact ⟨w,⟨e.inject ((m.natural f w).trans h),rfl⟩,fun _ t => e.inject t.2⟩

include e in
theorem nd {x} (a : A.obj x) :
    Nondegenerate (Support.thetaSystem n) A a ↔
      Nondegenerate (Support.thetaSystem n) B (m.app a) := by
  constructor
  · intro h
    apply of_stabilizers
    intro f u
    exact (thetaClosed n).stabilizer h (e.inject ((m.natural f a).trans u))
  intro h y f u b w
  exact h f u (m.app b) ((m.natural f b).symm.trans (congrArg m.app w))

theorem total_eq {x} (a : A.obj x) :
    total (X := B) (m.app a) = m.app (total (X := A) a) :=
  (m.natural _ a).symm

end ActiveEmbedding

end
end WeakUnits.Theta
