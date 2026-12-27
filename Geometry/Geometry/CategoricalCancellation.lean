module
public import Geometry.LocalizationTransport

@[expose] public section

/-! # Two-out-of-three for categorical equivalences and inverse image of marked functors -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn)
variable {K L X Y Z T : SSet.{u}}

namespace Marked
variable {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}

open SSet (mapHomotopyCategory)
open SimplicialHo (map_comp)

theorem cancel_right {p : X ⟶ Y} {q : Y ⟶ Z} (h : Categorical q) (t : Categorical (p ≫ q)) :
    Categorical p := by
  intro T _
  have := h T inferInstance
  have b := t T inferInstance
  rw [pre_map,NatTrans.comp_app,map_comp] at b
  exact Functor.isEquivalence_of_comp_left (mapHomotopyCategory ((pre q).app T)) _

theorem cancel_left {p : X ⟶ Y} {q : Y ⟶ Z} (h : Categorical p) (t : Categorical (p ≫ q)) :
    Categorical q := by
  intro T _
  have := h T inferInstance
  have b := t T inferInstance
  rw [pre_map,NatTrans.comp_app,map_comp] at b
  exact Functor.isEquivalence_of_comp_right _ (mapHomotopyCategory ((pre p).app T))

theorem square_iff {s : X ⟶ Y} {t : Z ⟶ T} {p : X ⟶ Z} {q : Y ⟶ T}
    (h : Categorical s) (u : Categorical t) (e : s ≫ q = p ≫ t) :
    Categorical q ↔ Categorical p :=
  ⟨fun k => cancel_right u (e ▸ test_comp h k),fun k =>
    cancel_left h (e.symm ▸ test_comp k u)⟩

theorem inverts_iso (e : K ≅ X) :
    Inverts (fun a => W (e.hom.app _ a)) (e.hom ≫ i) ↔ Inverts W i := by
  refine ⟨?_,fun h x k => h _ k⟩
  intro h x d
  have r : e.hom.app _ (e.inv.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) x
  have v := h (e.inv.app _ x) ((congrArg W r).mpr d)
  change IsoEdge (X := Y) (i.app _ (e.hom.app _ (e.inv.app _ x))) at v
  rwa [r] at v

end Marked
end
end WeakUnits.Geometry.Joyal
