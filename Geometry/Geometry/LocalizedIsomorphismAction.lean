module
public import Geometry.LocalizedArrowAction

@[expose] public section

/-! # Transporting isomorphisms between arbitrary presentations -/
namespace WeakUnits.Geometry.Localization.Targets
open CategoryTheory Categories
open scoped Simplicial
open Ordinary (Relative RelFun)
open Rezk.Kan Joyal.Marked
noncomputable section
variable {C D : Relative.{1,0}} [(weak C).IsMultiplicative]
    {X Y : SSet.{1}} {i : original C ⟶ X} {j : original D ⟶ Y}
    {A B E : Base C}
theorem send_id (m : IsLocalization (marked C) i) (n : IsLocalization (marked D) j)
    (F : RelFun C D) (A : Base C) :
    send m n F (A := A) (B := A) (𝟙 ((chosenHo i).obj A)) =
      𝟙 ((chosenHo j).obj ((functor F.toFun).obj A)) := by
  have h := send_map m n F (𝟙 A)
  simp only [CategoryTheory.Functor.map_id] at h
  exact h

def sendIso (m : IsLocalization (marked C) i) (n : IsLocalization (marked D) j)
    (F : RelFun C D) (e : (chosenHo i).obj A ≅ (chosenHo i).obj B) :
    (chosenHo j).obj ((functor F.toFun).obj A) ≅ (chosenHo j).obj ((functor F.toFun).obj B) where
  hom := send m n F e.hom
  inv := send m n F e.inv
  hom_inv_id := ((send_comp m n F e.hom e.inv).symm.trans
    (congrArg (send m n F (A := A) (B := A)) e.hom_inv_id)).trans (send_id m n F A)
  inv_hom_id := ((send_comp m n F e.inv e.hom).symm.trans
    (congrArg (send m n F (A := B) (B := B)) e.inv_hom_id)).trans (send_id m n F B)

end
end WeakUnits.Geometry.Localization.Targets
