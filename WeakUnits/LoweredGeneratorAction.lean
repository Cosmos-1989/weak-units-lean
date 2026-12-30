module
public import WeakUnits.RaisedActiveLifting

@[expose] public section

/-! # Recovering the generator action at the exact height of an attachment -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse
noncomputable section
variable {n : Nat} {A B C D : SetPre (theta n)} {J K : Type} {w : (theta n).Obj}
    {s : NerveStep A B J w} {t : NerveStep C D K w}
theorem Subst.at_height {a : NatMap A C} {j : J → K}
    {p : NatMap (B.pull (Reduction.top n).r) (D.pull (Reduction.top n).r)}
    (h : s.raise.Subst t.raise (a.pull (Reduction.top n).r) j p) :
    ∃ b : NatMap B D, s.Subst t a j b ∧ b.pull (Reduction.top n).r = p :=
  ⟨_,Subst.down h,Reduction.pull_descend (Reduction.inclusion n) p⟩

theorem Subst.at_height₂ {a : NatMap A C} {j : J → K}
    {p : NatMap ((B.pull (Reduction.top n).r).pull (Reduction.top (n+1)).r)
      ((D.pull (Reduction.top n).r).pull (Reduction.top (n+1)).r)}
    (h : s.raise.raise.Subst t.raise.raise
      ((a.pull (Reduction.top n).r).pull (Reduction.top (n+1)).r) j p) :
    ∃ b : NatMap B D, s.Subst t a j b ∧
      (b.pull (Reduction.top n).r).pull (Reduction.top (n+1)).r = p := by
  obtain ⟨q,d,rfl⟩ := h.at_height
  obtain ⟨b,w,rfl⟩ := d.at_height
  exact ⟨b,w,rfl⟩

end
end WeakUnits.Theta.NerveStep
