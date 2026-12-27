module
public import Geometry.FunctorQuasicategories

@[expose] public section

/-! # Extracting actual inverse maps from the homotopy categories of internal homs -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

open MonoidalClosed
variable {f g : K ⟶ L} {s : L ⟶ K}

def Same (f g : K ⟶ L) := Nonempty (named f ≅ named g)

theorem Same.left {r : P ⟶ K} (h : Same f g) : Same (r ≫ f) (r ≫ g) :=
  ⟨eqToIso (named_pre r f).symm ≪≫ (mapHomotopyCategory ((pre r).app L)).mapIso h.some ≪≫
    eqToIso (named_pre r g)⟩

theorem Same.right {r : L ⟶ P} (h : Same f g) : Same (f ≫ r) (g ≫ r) :=
  ⟨eqToIso (named_post f r).symm ≪≫ (mapHomotopyCategory ((ihom K).map r)).mapIso h.some ≪≫
    eqToIso (named_post g r)⟩

theorem Categorical.reflects (h : Categorical f) [P.Quasicategory] {a b : L ⟶ P}
    (e : Same (f ≫ a) (f ≫ b)) : Same a b := by
  let T := mapHomotopyCategory ((pre f).app P)
  let _ : T.IsEquivalence := h P inferInstance
  exact ⟨T.preimageIso (eqToIso (named_pre f a) ≪≫ e.some ≪≫ eqToIso (named_pre f b).symm)⟩

theorem Categorical.inverse (h : Categorical f) [K.Quasicategory] [L.Quasicategory] :
    ∃ s : L ⟶ K, Same (𝟙 K) (f ≫ s) ∧ Same (𝟙 L) (s ≫ f) := by
  let T := mapHomotopyCategory ((pre f).app K)
  let _ : T.IsEquivalence := h K inferInstance
  obtain ⟨w,⟨p⟩⟩ := (show ∃ w, Nonempty (T.obj w ≅ named (𝟙 K)) from
    ⟨_,⟨T.objObjPreimageIso (named (𝟙 K))⟩⟩)
  obtain ⟨s,rfl⟩ := (objectOfMap L K).surjective w
  have l : Same (𝟙 K) (f ≫ s) := ⟨p.symm ≪≫ eqToIso (named_pre f s)⟩
  refine ⟨s,l,h.reflects ?_⟩
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using l.right (r := f)

end
end WeakUnits.Geometry.SimplicialHo
