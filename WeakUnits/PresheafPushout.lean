module
public import WeakUnits.GlobeCoproduct

@[expose] public section

/-! # The pushout of the generating globes in simplicial presheaves -/

namespace WeakUnits.Theta
open Site
noncomputable section

namespace NerveStep
variable {C : Cat} {P Q : SetPre C} {I : Type}
variable {n : Nat} {L H : SetPre (theta n)} {z : (theta n).Obj}
    (s : NerveStep L H I z)

theorem attach : SmallObject.Attachment (rims I z).const s.walls.const
    s.globes.const s.base.const := by
  refine ⟨?_,s.square_mono,?_,?_,?_⟩
  · exact Transform.ext fun x m d =>
      congrArg (fun f : NatMap ((Support.thetaSystem n).proper z).asPre s.domain.asPre =>
        f.app (x := x) d.2) (s.square d.1).symm
  · intro x m d
    by_cases h : s.old.has d.val
    · exact .inl ((s.old_domain_iff d).mp h)
    obtain ⟨i,t,b⟩ := s.attachment.cover d.val d.property h
    exact .inr ⟨⟨i,t⟩,Subtype.ext b⟩
  · intro x m y v e
    have h := (s.old_domain_iff (s.globes.app y)).mpr ⟨v,e.symm⟩
    exact ⟨⟨y.1,y.2,(s.attachment.boundary y.1 y.2).mp h⟩,rfl⟩
  intro x m y v e h
  have hy : ¬ s.old.has (s.globes.app y).val := fun w => h ((s.old_domain_iff _).mp w)
  have hw : s.globes.app y = s.globes.app v := e
  have hv : ¬ s.old.has (s.globes.app v).val := hw ▸ hy
  exact s.attachment.separate y.1 v.1 y.2 v.2
    (fun l => hy ((s.attachment.boundary y.1 y.2).mpr l))
    (fun l => hv ((s.attachment.boundary v.1 v.2).mpr l))
    (congrArg Subtype.val hw)

/-- The attaching square is a pushout in simplicial presheaves. -/
theorem pushout_presheaf : SmallObject.Pushout (rims I z).const s.walls.const
    s.globes.const s.base.const :=
  s.attach.pushout

theorem generator_map (i : I) :
    (summand i (yo z)).const.thenMap (s.globes.const.thenMap s.comparison.const) =
      (s.attachment.atCell i).const := rfl

theorem lower_map : s.base.const.thenMap s.comparison.const = s.inc.const := rfl

theorem boundary_map (i : I) :
    (summand i ((Support.thetaSystem n).proper z).asPre).const.thenMap s.walls.const =
      (s.boundary i).const := rfl

end NerveStep
end
end WeakUnits.Theta
