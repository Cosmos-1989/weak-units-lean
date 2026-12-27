module
public import WeakUnits.ReverseLocalization

@[expose] public section

/-! # The prescribed functors are inverse on the spaces of inverting functors -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    {Z : Space.{1} 1}
noncomputable section

/-- The equivalence on spaces of functors is witnessed by restriction
along the specified inverse. -/
def Paired (F : RelFun C D) (G : RelFun D C) : Prop :=
  ∀ {Z : Space.{1} 1}, CSS.Complete Z →
    Homotopic (Hom.id _) ((pull F Z).comp (pull G Z)) ∧
    Homotopic (Hom.id _) ((pull G Z).comp (pull F Z))

theorem Paired.swap (a : Paired F G) : Paired G F :=
  fun k => ⟨(a k).2,(a k).1⟩

theorem Paired.equivalence (a : Paired F G) : Equivalence F :=
  fun k => ⟨pull G _,a k⟩

theorem transfer_homotopy (i : Ids D) (k : CSS.Complete Z)
    (p : Homotopic (Hom.id _) ((Kan.pre (nerveMap F) Z).comp (Kan.pre (nerveMap G) Z))) :
    Homotopic (Hom.id _) ((pull F Z).comp (pull G Z)) := by
  apply (relative i k).invertible.reflect_pre
  exact p.zero.post (restriction i Z)

theorem paired (d : DiagramInverses F G) (c : WeakLaws C) (e : WeakLaws D)
    (i : Ids C) (j : Ids D) : Paired F G := by
  intro Z k
  have a : Homotopic (Hom.id _) ((Kan.pre (nerveMap F) Z).comp (Kan.pre (nerveMap G) Z)) :=
    (Selected.chain e d.2.global_chain).before Z
  have b : Homotopic (Hom.id _) ((Kan.pre (nerveMap G) Z).comp (Kan.pre (nerveMap F) Z)) :=
    (Kan.mapping (d.nerve c e).joint k.fibrant).reflect_pre (a.post (Kan.pre (nerveMap F) Z))
  exact ⟨transfer_homotopy j k a,transfer_homotopy i k b⟩

end
end WeakUnits.Rezk.Kan.MG
