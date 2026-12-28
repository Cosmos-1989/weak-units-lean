module
public import Geometry.MappingRepresentatives

@[expose] public section

/-! # Naturality on components in both variables of the internal hom -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

open MonoidalClosed

theorem pre_represented (a : K ⟶ L) (f : L ⟶ M) :
    ((MonoidalClosed.pre a).app M).app (op ⦋0⦌) (represented f) = represented (a ≫ f) :=
  compare_vertex (internal_pre a M).symm (vertexMap f)

theorem post_represented (f : K ⟶ L) (b : L ⟶ M) :
    ((ihom K).map b).app (op ⦋0⦌) (represented f) = represented (f ≫ b) :=
  compare_vertex (internal_post K b).symm (vertexMap f)

theorem natural_pre (h : ZeroType M) (a : K ⟶ L) (x : π₀ ((ihom L).obj M)) :
    mapsEquiv K h (mapπ₀ ((MonoidalClosed.pre a).app M) x) =
      mapsEquiv L h x ∘ mapπ₀ a := by
  obtain ⟨f,rfl⟩ := class_exists x
  rw [mapsEquiv_mk]
  change mapsEquiv K h (π₀.mk (X := (ihom K).obj M)
    (((MonoidalClosed.pre a).app M).app (op ⦋0⦌) (represented f))) = _
  rw [pre_represented,mapsEquiv_mk]
  funext c
  induction c with | mk _ => rfl

theorem natural_post (h : ZeroType L) (k : ZeroType M) (b : L ⟶ M) (x : π₀ ((ihom K).obj L)) :
    mapsEquiv K k (mapπ₀ ((ihom K).map b) x) = mapπ₀ b ∘ mapsEquiv K h x := by
  obtain ⟨f,rfl⟩ := class_exists x
  rw [mapsEquiv_mk]
  change mapsEquiv K k (π₀.mk (X := (ihom K).obj M)
    (((ihom K).map b).app (op ⦋0⦌) (represented f))) = _
  rw [post_represented,mapsEquiv_mk]
  funext c
  induction c with | mk _ => rfl

end
end WeakUnits.Geometry.Small
