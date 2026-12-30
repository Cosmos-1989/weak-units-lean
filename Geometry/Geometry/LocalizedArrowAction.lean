module
public import Geometry.LocalizedTargetArrows

@[expose] public section

/-! # Action of relative functors on arrows between localized objects -/
namespace WeakUnits.Geometry.Localization.Targets
open CategoryTheory Categories
open scoped Simplicial
open Ordinary (Relative RelFun)
open Rezk.Kan Joyal.Marked
noncomputable section
variable {C D : Relative.{1,0}} [(weak C).IsMultiplicative]
    {X Y : SSet.{1}} {i : original C ⟶ X} {j : original D ⟶ Y}
    {A B E : Base C}
/-- Pull an arrow of an arbitrary localization back to the word model.
Only the objects in the original category are needed. -/
def word (m : IsLocalization (marked C) i)
    (a : (chosenHo i).obj A ⟶ (chosenHo i).obj B) :
    (includeWords C).obj A ⟶ (includeWords C).obj B := by
  let _ := chosen_equivalence m
  exact (chosenWords m).preimage (X := (includeWords C).obj A)
    (Y := (includeWords C).obj B) a

theorem word_map (m : IsLocalization (marked C) i) (f : A ⟶ B) :
    word m ((chosenHo i).map f) = (includeWords C).map f := by
  let _ := chosen_equivalence m
  exact (chosenWords m).preimage_map ((includeWords C).map f)

theorem word_comp (m : IsLocalization (marked C) i)
    (a : (chosenHo i).obj A ⟶ (chosenHo i).obj B)
    (b : (chosenHo i).obj B ⟶ (chosenHo i).obj E) :
    word m (a ≫ b) = word m a ≫ word m b := by
  let _ := chosen_equivalence m
  exact (chosenWords m).preimage_comp (X := (includeWords C).obj A)
    (Y := (includeWords C).obj B) (Z := (includeWords C).obj E) a b

def send (m : IsLocalization (marked C) i) (n : IsLocalization (marked D) j)
    (F : RelFun C D) (a : (chosenHo i).obj A ⟶ (chosenHo i).obj B) :
    (chosenHo j).obj ((functor F.toFun).obj A) ⟶ (chosenHo j).obj ((functor F.toFun).obj B) :=
  (chosenWords n).map ((functor F.induced).map (word m a))

theorem send_map (m : IsLocalization (marked C) i) (n : IsLocalization (marked D) j)
    (F : RelFun C D) (f : A ⟶ B) :
    send m n F ((chosenHo i).map f) = (chosenHo j).map ((functor F.toFun).map f) := by
  unfold send
  rw [word_map]
  rfl

theorem send_comp (m : IsLocalization (marked C) i) (n : IsLocalization (marked D) j)
    (F : RelFun C D) (a : (chosenHo i).obj A ⟶ (chosenHo i).obj B)
    (b : (chosenHo i).obj B ⟶ (chosenHo i).obj E) :
    send m n F (a ≫ b) = send m n F a ≫ send m n F b := by
  unfold send
  rw [word_comp]
  exact (functor F.induced ⋙ chosenWords n).map_comp (word m a) (word m b)

end
end WeakUnits.Geometry.Localization.Targets
