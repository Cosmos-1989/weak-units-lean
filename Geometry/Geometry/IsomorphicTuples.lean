module
public import Geometry.TupleComposition
public import Geometry.FullTupleIsomorphism
public import Geometry.FullDiagramSubcomplex

@[expose] public section

/-! # Isomorphisms on simplex fibres of inclusions of diagram categories -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open Joyal (full)
open SegalFibre (Detected)
open SimplicialHo (diagrams)
variable {P : X _⦋0⦌ → Prop} {x : Vertices X m} {y : Vertices Y m}

theorem sendMaps_id (x : Vertices X m) :
    sendMaps (𝟙 X) x x rfl = 𝟙 (Maps x) := by
  apply (classified _ x).injective
  apply Subtype.ext
  change Δ[m] ◁ sendMaps (𝟙 X) x x rfl ≫ evaluateSimplex x = _
  erw [evaluate_send,Category.comp_id]
  rfl

theorem sendMaps_inverse {p : X ⟶ Y} {q : Y ⟶ X} (e : images p x = y)
    (s : images q y = x) (t : p ≫ q = 𝟙 _) :
    sendMaps p x y e ≫ sendMaps q y x s = 𝟙 _ := by
  rw [sendMaps_comp, sendMaps_eq t _ (show images (𝟙 X) x = x from rfl),sendMaps_id]

def tupleIso (i : X ≅ Y) (x : Vertices X m) : Maps x ≅ Maps (images i.hom x) :=
  let e : images i.inv (images i.hom x) = x :=
    funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) (x j)
  ⟨applyMap i.hom x, sendMaps i.inv _ _ e,
    sendMaps_inverse rfl e i.hom_inv_id, sendMaps_inverse e rfl i.inv_hom_id⟩

theorem diagram_fibre (K : SSet.{1}) (P : X _⦋0⦌ → Prop)
    (x : Vertices (diagrams K (full P : SSet)) m) :
    IsIso (applyMap ((ihom K).map (full P).ι) x) := by
  let i := Joyal.fullDiagramIso K P
  change IsIso (applyMap (i.hom ≫ (full (Joyal.valuesIn K P)).ι) x)
  rw [applyMap_comp]
  exact (tupleIso i x ≪≫ fullTupleIso (P := Joyal.valuesIn K P) (images i.hom x)).isIso_hom

end
end WeakUnits.Geometry.Rectangular
