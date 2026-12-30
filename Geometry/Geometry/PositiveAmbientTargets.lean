module
public import Geometry.AllPositivePresheaves
public import Geometry.PositiveIndices

@[expose] public section

/-! # An injectively fibrant positive presheaf admits all localized representatives -/
namespace WeakUnits.Geometry.Sites.PureAmbient
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {A B Z : PositiveDiagram W}
theorem target (h : Inert.Injective Z) :
    Relative.LocalTarget (diagrams W) Z := by
  intro X Y f w b
  let g := readPositiveMap f
  let H := positive g.tubeDiagram
  let l : (show PositiveDiagram W from X) ⟶ H := positiveSource X _ g.front
  let k : (show PositiveDiagram W from Y) ⟶ H := positiveSource Y _ g.back
  let r : H ⟶ (show PositiveDiagram W from Y) := positiveMap g.retract ≫ (recoverPositive Y).hom
  have wr : (diagrams W).weak r := (weak_iff r).mpr fun i =>
    Pasting.KanTest.of_equiv (Pasting.MappingCylinder.project_equiv (g.val i))
  have wl : (diagrams W).weak l := (weak_iff l).mpr fun i =>
    Pasting.KanTest.cancel_right (f := g.front.val i)
      (g := g.retract.val i) ((weak_iff r).mp wr i) ((weak_iff f).mp w i)
  have ml : Mono l := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro i
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro n
    exact (mono_iff_injective _).mpr (g.front_mono i.unop n.unop.len)
  have u : l ≫ r = f := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have v : k ≫ r = (diagrams W).one Y := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  obtain ⟨j,e⟩ := h l ml wl b
  exact ⟨k ≫ j,(Relative.descend (C := diagrams W) f l k r wr u v j).trans
    (congrArg (diagrams W).embed.map e)⟩

end
end WeakUnits.Geometry.Sites.PureAmbient
