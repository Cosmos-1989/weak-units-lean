module
public import WeakUnits.PartitionedSpaces

@[expose] public section

/-! # Each summand is a full fibre on components and on simplices -/
namespace WeakUnits.Pasting
noncomputable section
variable {I B : Type} {E : I → Simp} {Y : B → Simp} {f : I → B}
    {g : ∀ i, Map (E i) (Y (f i))}
namespace Partition
variable (p : Partition f g) {m : Nat} {b : B}

def component (p : Partition f g) (i : I) :
    SimpIso (E i) ((p.label (f i)).fibre i) where
  to := ⟨fun t => ⟨(g i).app t,p.applied i t⟩,fun u t => Subtype.ext ((g i).natural u t)⟩
  inv :=
    { app y := (p.hits i y.val y.property).choose
      natural := by
        intro n m u y
        apply p.mono i _
        rw [(g i).natural]
        exact (p.hits i _ ((((p.label (f i)).fibre i).act u y).property)).choose_spec.trans
          (congrArg ((Y (f i)).act u) (p.hits i y.val y.property).choose_spec.symm) }
  left x := p.mono i _ (p.hits i _ (p.applied i x)).choose_spec
  right y := Subtype.ext (p.hits i y.val y.property).choose_spec

include p

theorem injective (i : I) : Function.Injective (g i).components :=
  by
    intro a b e
    apply (p.component i).components_one
    apply (p.label (f i)).embed_inj i
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact e

theorem same_component {i l : I} {x : (E i).obj 0} {y : (E l).obj 0}
    (h : (⟨f i,(Y (f i)).cls ((g i).app x)⟩ : Σ b, (Y b).components) =
      ⟨f l,(Y (f l)).cls ((g l).app y)⟩) : i = l := by
  have e := congrArg (fun u : Σ b, (Y b).components => (p.label u.1).descend u.2) h
  exact (p.applied i x).symm.trans (e.trans (p.applied l y))

theorem truncated (h : ∀ i, Truncated (E i)) (b : B) : Truncated (Y b) := by
  apply (p.label b).truncated_of_fibres
  intro i
  apply Theta.truncated_if_inhabited
  intro x
  obtain ⟨k,z,e⟩ := p.cover x.val
  have t : i = k := x.property.symm.trans (p.unique_index _ e)
  subst k
  have s := (Sigma.mk.inj e).1
  subst b
  intro Z U V j
  exact (p.component i).symm.truncated (h i) j

end Partition
end
end WeakUnits.Pasting
