module
public import WeakUnits.FreeSubstitution

@[expose] public section

/-! # Full faithfulness of pullback along truncation for set-valued nerves -/
namespace WeakUnits.Theta
open Site
namespace Reduction
open Site
variable {C D : Cat} {H : Reduction C D} (h : FullyFaithful H.i)
    {K L : SetPre D}


noncomputable def descend (p : NatMap (K.pull H.r) (L.pull H.r)) : NatMap K L :=
  (restricted h K).to.seq ((p.pull H.i).seq (restricted h L).inv)

theorem descend_pull (p : NatMap K L) : descend h (p.pull H.r) = p := by
  apply NatMap.ext
  intro x t
  change L.res (inverse h x) (p.app (K.res (H.counit x) t)) = _
  rw [p.natural]
  exact (restricted h L).left _

include h in
theorem pull_injective {p q : NatMap K L} (e : p.pull H.r = q.pull H.r) : p = q :=
  (descend_pull h p).symm.trans ((congrArg (descend h) e).trans (descend_pull h q))

theorem pull_descend (p : NatMap (K.pull H.r) (L.pull H.r)) : (descend h p).pull H.r = p := by
  let r := (descend h p).pull H.r
  have l : H.lowerLabel (A := full K) r.label = H.lowerLabel (A := full K) p.label := by
    apply Label.ext
    intro x t _
    change (descend h p).app (K.res (H.counit x) t) =
      p.app (x := H.i.obj x) (K.res (H.counit x) t)
    rw [NatMap.natural]
    exact (restricted h L).right _
  have z := congrArg H.upperLabel l
  have q := (H.upper_lower (A := full K) r.label).symm.trans
    (z.trans (H.upper_lower (A := full K) p.label))
  exact congrArg Label.flatten (show r.label = p.label from q)

end Reduction
end WeakUnits.Theta
