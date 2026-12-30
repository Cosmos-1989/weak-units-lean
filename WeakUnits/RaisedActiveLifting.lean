module
public import WeakUnits.TransportActiveLifts

@[expose] public section

/-! # Propagation of unique decomposition lifting through truncation -/
namespace WeakUnits.Theta.NerveStep
open Site Collapse
noncomputable section
variable {n : Nat} {A B C D : SetPre (theta n)} {J K : Type} {w : (theta n).Obj}
    {s : NerveStep A B J w} {t : NerveStep C D K w}
/-- Lifting along a map of lower skeleta propagates to the new
stage along every map which takes each generator to a generator. -/
def Propagates (s : NerveStep A B J w) (t : NerveStep C D K w) : Prop :=
  ∀ {a : NatMap A C} {b : NatMap B D} {k : J → K},
    s.Subst t a k b → Pulls a → Pulls b

theorem Propagates.raise (h : Propagates s t) : Propagates s.raise t.raise := by
  intro a b k d u
  let l := Reduction.descend (Reduction.inclusion n) a
  let r := Reduction.descend (Reduction.inclusion n) b
  have e : s.Subst t l k r := by
    apply Subst.lowered
    unfold l r
    rw [Reduction.pull_descend, Reduction.pull_descend]
    exact d
  have p : Pulls r := h e (Pulls.down u)
  have v : Pulls (r.pull (Reduction.top n).r) := Pulls.up p
  unfold r at v
  rw [Reduction.pull_descend] at v
  intro x z
  exact v z

theorem of_geometry {s : NerveStep A B J (topGlobe n).obj}
    {t : NerveStep C D K (topGlobe n).obj}
    (p : s.Geometry) (q : t.Geometry) : Propagates s t := by
  intro a b k e v x r
  exact p.pulls q e v r

end
end WeakUnits.Theta.NerveStep
