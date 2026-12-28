module
public import WeakUnits.RelativeDiagramInverses

@[expose] public section

/-! # The same two functors on localized categories of strict relative diagrams -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

open Rezk Rezk.Kan

theorem localized (I : Relative.{0,0}) {F : RelFun C D} {G : RelFun D C}
    (h : DiagramInverses F G) (c : WeakLaws C) (d : WeakLaws D)
    (i : MG.Ids C) (j : MG.Ids D) :
    LocalizedInverses (post I F) (post I G) :=
  (inverses I h).localize_both (laws c) (laws d) (ids i) (ids j)

theorem detect {F : RelFun C D}
    (h : ∀ {x y} (f : C.Hom x y), D.weak (F.map f) ↔ C.weak f)
    {A B : (category I C).Obj} (a : (category I C).Hom A B) :
    (category I D).weak ((post I F).map a) ↔ (category I C).weak a :=
  ⟨fun g x => (h _).mp (g x),fun g x => (h _).mpr (g x)⟩

theorem natural_localized {F : RelFun C D} (g : RelFun J I) :
    ((pre C g).follow (post J F)).induced = ((post I F).follow (pre D g)).induced := rfl

/-- The tests for each source diagram can be made before uncurrying or
afterwards, with the same two comparison functors. -/
theorem test_on_product {F : RelFun C D} {G : RelFun D C}
    (h : DiagramInverses F G) (r : SingleRefinement C)
    (A B : RelFun J (category I C)) :
    DiagramSpan A B ↔ Zigzag ((uncurry A).follow F) ((uncurry B).follow F) :=
  span_iff.trans (r.through h)

end
end WeakUnits.Ordinary.Diagrams
