module
public import WeakUnits.PairedPresentations

@[expose] public section

/-! # Two-sided consequences of the comparisons on relative diagrams -/

namespace WeakUnits.Ordinary
open Rezk Rezk.Kan
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
noncomputable section

/-- The same two functors give the comparisons before completion,
on spaces of inverting functors and on localized words. -/
structure LocalizedInverses (F : RelFun C D) (G : RelFun D C) : Prop where
  forward : Resolved (nerveMap F)
  backward : Resolved (nerveMap G)
  higher : MG.Paired F G
  adjunction : Nonempty (AdjointPair F.induced G.induced)

theorem DiagramInverses.localize_both (d : DiagramInverses F G)
    (c : WeakLaws C) (e : WeakLaws D) (i : MG.Ids C) (j : MG.Ids D) :
    LocalizedInverses F G :=
  ⟨d.nerve c e,d.reverse_nerve c e,MG.paired d c e i j,d.adjoint⟩

namespace LocalizedInverses

theorem swap (h : LocalizedInverses F G) : LocalizedInverses G F :=
  let ⟨p⟩ := h.adjunction
  ⟨h.backward,h.forward,MG.Paired.swap h.higher,⟨p.swap⟩⟩

theorem infinity (h : LocalizedInverses F G) : MG.Equivalence F :=
  MG.Paired.equivalence h.higher

theorem ordinary (h : LocalizedInverses F G) : Equivalence F.induced :=
  let ⟨p⟩ := h.adjunction
  p.equivalence

end LocalizedInverses

end
end WeakUnits.Ordinary
