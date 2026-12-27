module
public import WeakUnits.GlobularTest
public import WeakUnits.SubstitutionSkeleton

@[expose] public section

/-! # Pointwise description of the three attaching inclusions -/

namespace WeakUnits.Theta
open Site
noncomputable section
namespace GlobularTest
variable {n : Nat} {L H : SetPre (theta n)} {I : Type} {z w : (theta n).Obj}
    {d : GlobeFaces (Support.thetaSystem n) z w}
    {l : NatMap L H} {t : I → H.obj w} {a : I → Bool → L.obj z}
theorem free_iff : Free d l t a ↔ FreeExtension d l t a := by
  constructor
  · intro h
    refine ⟨strict_iff.mp h.strict,h.sides,?_⟩
    intro M k p b g
    obtain ⟨q,u,v,one⟩ := h.universal (strict_iff.mpr k) p b g
    refine ⟨q,NatMap.ext u,v,fun r f => one r fun x => ?_⟩
    exact congrArg (fun m => NatMap.app m x) f
  intro h
  refine ⟨strict_iff.mpr h.strict,h.sides,?_⟩
  intro M k p b g
  obtain ⟨q,u,v,one⟩ := h.universal (strict_iff.mp k) p b g
  exact ⟨q,fun x => congrArg (fun m => NatMap.app m x) u,v,fun r f => one r (NatMap.ext f)⟩

variable (s : NerveStep L H I w)

theorem old {x} (v : H.obj x) : s.old.has v ↔ ∃ y, s.inc.app y = v :=
  ⟨fun h => ⟨_,congrArg Subtype.val (s.start.left (x := x) ⟨v,h⟩)⟩,
    by rintro ⟨u,rfl⟩; exact (s.start.inv.app u).property⟩

theorem pastes : Pastes (Support.thetaSystem n) w s.inc s.generator := by
  refine ⟨fun _ => s.inc_inj,?_,?_,s.domain,?_,?_⟩
  · intro x i f
    rw [← old,show H.res f (s.generator i) = _ from (s.attachment.atCell i).yoneda f]
    exact (s.attachment.boundary i f).trans ((Support.thetaSystem n).proper_iff f)
  · intro x i j f g h k e
    have r := ((s.attachment.atCell i).yoneda f).symm.trans
      (e.trans ((s.attachment.atCell j).yoneda g))
    obtain ⟨rfl,u⟩ := Sigma.mk.inj (s.attachment.separate i j f g
      (fun b => ((Support.thetaSystem n).proper_iff f).mp b h)
      (fun b => ((Support.thetaSystem n).proper_iff g).mp b k) r)
    exact ⟨rfl,eq_of_heq u⟩
  · intro x v
    rw [← old]
    constructor
    · intro h
      by_cases b : s.old.has v
      · exact .inl b
      obtain ⟨i,f,r⟩ := s.attachment.cover v h b
      exact .inr ⟨i,f,((s.attachment.atCell i).yoneda f).trans r⟩
    rintro (b|⟨i,f,rfl⟩)
    · exact s.attachment.old _ b
    rw [show H.res f (s.generator i) = _ from (s.attachment.atCell i).yoneda f]
    exact s.attachment.land _ _
  intro T k
  exact (exact_mapping (top s.domain)).mpr ((s.strong.2 (local_iff.mp k)).1)

end GlobularTest
end
end WeakUnits.Theta
