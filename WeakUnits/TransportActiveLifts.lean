module
public import WeakUnits.SubstitutionHeight
public import WeakUnits.FreeErasure
public import WeakUnits.StepComparison

@[expose] public section

/-! # Unique active extension under composition, coordinates and change of height -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse Expansion
noncomputable section
variable {n : Nat} {A B C : SetPre (theta n)}
    {f : NatMap A B} {g : NatMap B C}
theorem Pulls.seq (p : Pulls f) (q : Pulls g) : Pulls (f.seq g) := by
  intro x a y u k c e
  obtain ⟨b,⟨d,w⟩,j⟩ := q (f.app a) u k c e
  obtain ⟨z,⟨r,s⟩,l⟩ := p a u k b d
  refine ⟨z,⟨r,(congrArg g.app s).trans w⟩,?_⟩
  rintro t ⟨h,i⟩
  exact l t ⟨h,j (f.app t) ⟨(f.natural u t).symm.trans (congrArg f.app h),i⟩⟩

theorem Pulls.iso (q : SetIso A B) : Pulls q.to := by
  intro x a y u _ b e
  refine ⟨q.inv.app b,⟨(q.inv.natural u b).symm.trans
    ((congrArg q.inv.app e).trans (q.left _)),q.right _⟩,?_⟩
  exact fun t h => (q.left _).symm.trans (congrArg q.inv.app h.2)

theorem Pulls.down {F : NatMap (A.pull (Reduction.top n).r) (B.pull (Reduction.top n).r)}
    (p : Pulls F) : Pulls (Reduction.descend (Reduction.inclusion n) F) := by
  have k : Pulls (F.pull (Reduction.top n).i) := by
    intro x a y u h b e
    exact p a _ ((GlobeFaces.include_active n u).mpr h) b e
  intro x a
  exact Pulls.seq (iso (Reduction.restricted (Reduction.inclusion n) A))
    (Pulls.seq k (iso (Reduction.restricted (Reduction.inclusion n) B).symm)) a

theorem Pulls.iff_up : Pulls (f.pull (Reduction.top n).r) ↔ Pulls f :=
  ⟨fun h => (Reduction.descend_pull (Reduction.inclusion n) f) ▸ h.down,Pulls.up⟩

end
end WeakUnits.Theta.NerveStep
