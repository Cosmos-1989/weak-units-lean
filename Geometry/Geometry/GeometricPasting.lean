module
public import Geometry.UniversalDeformation
public import WeakUnits.PastingAfterReflection

@[expose] public section

/-! # A fibrewise form of the pasting theorem on geometric realizations -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Theta.NerveStep Theta.SmallObject
variable {n : ℕ}

def RealizedEquivalence {X Y : Pasting.Simp} (f : Pasting.Map X Y) :=
  ∃ e : ContinuousMap.HomotopyEquiv (space X) (space Y), e.toFun = (realize f).hom

theorem of_hequiv {X Y : Pasting.Simp} {f : Pasting.Map X Y} (h : Pasting.HEquiv f) :
    RealizedEquivalence f := ⟨equivalence (Pasting.KanTest.of_equiv h),rfl⟩

structure Attached {U V : Pre (theta n)} (f : Transform U V) : Prop where
  localComparison : LocalComparison f
  extension : ∀ T, SegalFibrant (Support.thetaSystem n) T →
    Fibrewise.Universal (realize (f.into T)).hom
  segal : ∀ x, RealizedEquivalence ((Entire.Segal.map (Support.thetaSystem n) f).val x)
  complete : ∀ x, RealizedEquivalence ((Realization.Completion.map f).val x)

theorem attached {U V : Pre (theta n)} {f : Transform U V} (c : LocalComparison f) : Attached f :=
  ⟨c,fun T h => Fibrewise.universal (c.mapping T h).1,
    fun x => of_hequiv (c.segal x),fun x => of_hequiv (c.complete x)⟩

variable {I : Type} {L H : SetPre (theta n)} {z : (theta n).Obj} (s : NerveStep L H I z)

def PastingLaw :=
  Pushout (rims I z).const s.walls.const s.globes.const s.base.const ∧
    ∀ {U : Pre (theta n)} (i : Transform (copies I (yo z)).const U) (j : Transform L.const U),
    Pushout (rims I z).const s.walls.const i j →
      ∃ f : Transform U H.const,
        i.thenMap f = s.globes.const.thenMap s.comparison.const ∧
        j.thenMap f = s.inc.const ∧
        (∀ g, i.thenMap g = s.globes.const.thenMap s.comparison.const →
          j.thenMap g = s.inc.const → g = f) ∧ Attached f

theorem attach : PastingLaw s := by
  refine ⟨s.pasting.1,?_⟩
  intro U i j h
  obtain ⟨f,a,b,u,c⟩ := s.pasting.2 i j h
  exact ⟨f,a,b,u,attached c⟩

open Rewriting

/-- Any choices of the three pushouts are allowed. Realizing restriction
into a Segal target gives a deformation over its entire codomain. -/
theorem theorem_1_3 {P : Rules} {Z : Three P} (C : Computad Z) :
    PastingLaw C.first ∧ PastingLaw C.second ∧ PastingLaw C.third :=
  ⟨attach C.first,attach C.second,attach C.third⟩

end
end WeakUnits.Geometry
