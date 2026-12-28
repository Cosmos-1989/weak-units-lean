module
public import Geometry.DiagonalDK
public import Geometry.QuasiMappingComponents

@[expose] public section

/-! # Full mapping-space conclusions for a comparison of relative categories -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open Rectangular (MappingSpace Maps rowVertices diagonalVertices fromHorizontal
  throughDiagonal includeMaps nextTuple sendMaps sendDiagonal)

structure FullOnSpaces (F : RelFun C D) : Prop where
  segal : LocalComparison F
  categorical : SimplicialHo.Categorical (inducedQuasi F)
  diagonal : ∀ x y, Detected (between F x y)
  arrows : ∀ x y, Detected (quasiOnMaps F x y)
  simplices : ∀ {m : ℕ} (v : Rectangular.Vertices (quasi C) m),
    Detected (Rectangular.applyMap (inducedQuasi F) v)

theorem fullOnSpaces (s : LocalComparison F)
    (h : SimplicialHo.Categorical (inducedQuasi F)) : FullOnSpaces F := by
  let _ := isQuasi C
  let _ := isQuasi D
  exact ⟨s,h,fun x y => Rectangular.diagonal_detected (CSS.isComplete C)
    (CSS.isComplete D) (f := CSS.induced F) h _ _ (induced_endpoints F x y),
    quasiOnMaps_detected h,fun v => Rectangular.applyMap_detected h v⟩

theorem Comparison.fullOnSpaces (d : Comparison F G) : FullOnSpaces F ∧ FullOnSpaces G :=
  ⟨Localization.fullOnSpaces d.homs.1 d.categorical.1,
    Localization.fullOnSpaces d.homs.2 d.categorical.2⟩

/-- An arbitrary pair of vertices of the localized quasicategory. -/
theorem FullOnSpaces.pair (d : FullOnSpaces F) (x y : (quasi C) _⦋0⦌) :
    ∃ p : MappingSpace (quasi C) x y ⟶ MappingSpace (quasi D)
        ((inducedQuasi F).app _ x) ((inducedQuasi F).app _ y),
      Detected p ∧ p ≫ includeMaps (Rectangular.pairVertices (X := quasi D)
        ((inducedQuasi F).app _ x) ((inducedQuasi F).app _ y)) =
        includeMaps (Rectangular.pairVertices (X := quasi C) x y) ≫
          (ihom Δ[1]).map (inducedQuasi F) := by
  let _ := isQuasi C
  let _ := isQuasi D
  let f := inducedQuasi F
  let a := Rectangular.pairVertices (X := quasi C) x y
  let b := Rectangular.pairVertices (X := quasi D) (f.app _ x) (f.app _ y)
  have w : Rectangular.images f a = b := by
    funext i
    unfold a b Rectangular.images Rectangular.pairVertices
    split <;> rfl
  exact ⟨sendMaps f a b w,Rectangular.sendMaps_detected d.categorical a b w,
    Rectangular.sendMaps_natural f a b w⟩

end
end WeakUnits.Geometry.Localization
