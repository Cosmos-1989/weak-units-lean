module
public import WeakUnits.StrictRestriction
public import WeakUnits.CoskeletonSegal

@[expose] public section

/-! # Testing a lower skeleton with an arbitrary lower Segal space -/

namespace WeakUnits.Theta
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {z : C.Obj} {n : Nat}

namespace Reduction

theorem exact_restricted (h : FullyFaithful H.i) {Y : Pre D} {N : SetPre D} {A B : Part N}
    (k : Exact Y A B) : Exact ((Y.pull H.r).pull H.i) A B := by
  refine ⟨k.choose,?_⟩
  intro P U V i p q l
  let a := restricted h (power Y V)
  let b := restricted h (power Y U)
  obtain ⟨w,r,t⟩ := k.choose_spec i (p.post a.inv) (q.post b.inv)
    (congrArg (fun c => Label.post c b.inv) l)
  exact ⟨w.post a.to,(congrArg (fun c => Label.post c a.to) r).trans
    (Label.ext fun _ _ => a.right _),(congrArg (fun c => Label.post c b.to) t).trans
    (Label.ext fun _ _ => b.right _)⟩

variable {Y : Pre (theta n)}

theorem lower_proper (k : SegalFibrant (Support.thetaSystem n) Y)
    {x : (theta (n+1)).Obj} (l : (height (n+1)).low x)
    (g : ¬ (Support.thetaSystem (n+1)).globe x) :
    Exact (Y.pull (top n).r) ((Support.thetaSystem (n+1)).proper x) (full _) := by
  obtain ⟨w,rfl⟩ := (low_iff n x).mp l
  have u := (Support.thetaSystem n).proper_parts
    (cylinders_of_retracts (Moving.of_injective k.injective)) k.locality
    (fun p => g ((included_globe n w).mpr p))
  exact ((top n).representable w).symm.exact (SetIso.Takes.reverse (boundary n w))
    (SetIso.Takes.reverse ((top n).representable w).takes_full)
    (((top n).exact_iff (Site.top _)).mpr (exact_restricted (inclusion n) u))

theorem lower_exact (k : SegalFibrant (Support.thetaSystem n) Y)
    (x : (theta (n+1)).Obj) :
    Exact (Y.pull (top n).r)
      (((Support.thetaSystem (n+1)).core x).inter ((height (n+1)).sk x))
      ((height (n+1)).sk x) := by
  apply ((height (n+1)).restricted x).exact
  intro j p
  have h : (height (n+1)).low ((Support.thetaSystem (n+1)).image p.inc) := p.inside
  rw [((Support.thetaSystem (n+1)).embed_eq p.emb).1] at h
  exact lower_proper k h p.ng

end Reduction

end
end WeakUnits.Theta
