module
public import Geometry.MarkedSourceChange

@[expose] public section

/-! # Changing the target of a marked localization and cancelling the localization map -/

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
open SimplicialHo (map_comp categorical_iff)

theorem test_comp {p : X ⟶ Y} {q : Y ⟶ Z} (h : Categorical p) (k : Categorical q) :
    Categorical (p ≫ q) := by
  intro T _
  have := h T inferInstance
  have := k T inferInstance
  rw [pre_map,NatTrans.comp_app,map_comp]
  infer_instance

theorem on_ho [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (h : Categorical p) :
    (mapHomotopyCategory p).IsEquivalence := by
  obtain ⟨_,k⟩ := categorical_iff.mp h
  exact k.equivalence.isEquivalence_functor

theorem restrict_comp (h : Inverts W i) (p : Y ⟶ Z) (T : SSet.{u}) :
    restrict (h.post p) T = (pre p).app T ≫ restrict h T := by
  apply (cancel_mono (inclusion W T)).mp
  rw [Category.assoc,restrict_inclusion,restrict_inclusion,pre_map,NatTrans.comp_app]

theorem IsLocalization.post_iff (d : IsLocalization W i) [Z.Quasicategory] (p : Y ⟶ Z) :
    IsLocalization W (i ≫ p) ↔ Categorical p := by
  let _ := d.target
  constructor
  · intro t T _
    let _ := quasi W T
    have a := on_ho (t.universal T)
    have := on_ho (d.universal T)
    rw [restrict_comp d.arrows p T,map_comp] at a
    exact Functor.isEquivalence_of_comp_right _ (mapHomotopyCategory (restrict d.arrows T))
  · intro h
    refine ⟨inferInstance,d.arrows.post p,?_⟩
    intro T _
    rw [restrict_comp d.arrows p T]
    exact test_comp (h.onTargets T) (d.universal T)

end Marked
end
end WeakUnits.Geometry.Joyal
