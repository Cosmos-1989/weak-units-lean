module
public import Geometry.StrictComparisonOfModels
public import Geometry.ModelHomotopyClasses

@[expose] public section

/-! # Mapping components between complete models in a specified localization -/
namespace WeakUnits.Geometry.Localization.StrictTest
open CategoryTheory Opposite Categories
open scoped Simplicial WeakUnits.Geometry.Sites
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Linked)
noncomputable section
variable {I : Theta.Cat} (P : Sites.Presented I)
    {Y : SSet.{1}} {j : original (Sites.models P.models) ⟶ Y}
    {A B : Base (Sites.models P.models)}

theorem map_iff (a : IsLocalization (marked (Sites.models P.models)) j) (f g : A ⟶ B) :
    (chosenHo j).map f = (chosenHo j).map g ↔ Sites.component f.hom = Sites.component g.hom := by
  let _ := chosen_equivalence a
  have k : (chosenHo j).map f = (chosenHo j).map g ↔
      (includeWords (Sites.models P.models)).map f = (includeWords (Sites.models P.models)).map g := by
    rw [← chosen_factor a]
    exact ⟨fun h => (chosenWords a).map_injective h,fun h => congrArg (chosenWords a).map h⟩
  refine k.trans ?_
  rw [← (P.modelWords A.val B.val).injective.eq_iff,P.modelWords_map,P.modelWords_map]
  rfl

end
end WeakUnits.Geometry.Localization.StrictTest
