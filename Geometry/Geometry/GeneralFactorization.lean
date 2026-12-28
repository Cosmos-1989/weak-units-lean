module
public import Geometry.FullLinkedVertices

@[expose] public section

/-! # Factorization and uniqueness without monomorphic localization units -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical Related)
variable {W : X _⦋1⦌ → Prop} {i j : X ⟶ Y}

open SimplicialHo (same_iff)
open Image (Linked)

theorem equivalent_vertices [T.Quasicategory] (f g : X ⟶ T) :
    Linked (X := diagrams X T) (vertices X T f) (vertices X T g) ↔ Related f g :=
  same_iff

namespace Marked

/-- An invertible transformation after restriction lifts to an invertible
transformation between the original functors. -/
theorem IsLocalization.uniqueness (a : IsLocalization W i) [T.Quasicategory] {f g : Y ⟶ T}
    (h : Related (i ≫ f) (i ≫ g)) : Related f g := by
  let _ := quasi W T
  apply (equivalent_vertices _ _).mp
  apply (Image.linked_iff (a.universal T) _ _).mp
  apply Image.full_linked (P := selected W T)
  change Linked (X := diagrams X T) (((pre i).app T).app _ (vertices Y T f))
    (((pre i).app T).app _ (vertices Y T g))
  rw [vertices_pre, vertices_pre]
  exact (equivalent_vertices _ _).mpr h

/-- Arbitrary localization functors need not be monomorphisms. The
factorization over them is specified up to natural equivalence. -/
theorem IsLocalization.factor (a : IsLocalization W i) [T.Quasicategory] {f : X ⟶ T}
    (h : Inverts W f) : ∃ g : Y ⟶ T, Related (i ≫ g) f := by
  let v := fullVertex (selected W T) (vertices X T f) ((vertex _ _).mpr h)
  obtain ⟨r, k⟩ := a.comparison T
  have w := (Image.link k.counit v).symm.map (inclusion W T)
  change Linked (X := diagrams X T) (((pre i).app T).app _ (r.app _ v))
    (vertices X T f) at w
  obtain ⟨g, e⟩ := (vertices Y T).surjective (r.app _ v)
  rw [← e, vertices_pre] at w
  exact ⟨g, (equivalent_vertices _ _).mp w⟩

end Marked

end
end WeakUnits.Geometry.Joyal
