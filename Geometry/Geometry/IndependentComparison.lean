module
public import Geometry.AllDiagramFibres

@[expose] public section

/-! # Comparison in any two models and for every pair of induced functors -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open Rectangular (MappingSpace Maps rowVertices diagonalVertices fromHorizontal
  throughDiagonal includeMaps nextTuple sendMaps sendDiagonal)

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}

/-- An extension exists and is unique up to an invertible transformation.
No monomorphism assumption is made on either localization. -/
structure Extensions (F : RelFun C D) (i : original C ⟶ X) (j : original D ⟶ Y) : Prop where
  exists_map : ∃ p, OverFunctor F i j p
  unique : ∀ {p p'}, OverFunctor F i j p → OverFunctor F i j p' → Related p p'

theorem extensions (F : RelFun C D)
    (a : IsLocalization (marked C) i) (b : IsLocalization (marked D) j) :
    Extensions F i j :=
  ⟨over_exists F a b,fun u v => u.unique a b v⟩

structure InModels (F : RelFun C D) (G : RelFun D C)
    (i : original C ⟶ X) (j : original D ⟶ Y) : Prop where
  forward : Extensions F i j
  backward : Extensions G j i
  compare : ∀ {p q}, OverFunctor F i j p → OverFunctor G j i q →
    Pair p q ∧ Rectangular.OnDiagrams p ∧ Rectangular.OnDiagrams q

/-- Quantify over both the models and the extensions of the two prescribed
relative functors. All simplicial sets are in the universe of the nerves. -/
def Independent (F : RelFun C D) (G : RelFun D C) : Prop :=
  ∀ {X Y : SSet.{1}} {i : original C ⟶ X} {j : original D ⟶ Y},
    IsLocalization (marked C) i → IsLocalization (marked D) j → InModels F G i j

theorem Comparison.in_models [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    (d : Comparison F G) : Independent F G := by
  intro X Y i j a b
  refine ⟨extensions F a b, extensions G b a, ?_⟩
  intro p q u v
  have t := d.independent a b u v
  exact ⟨t,Rectangular.diagram_pair t⟩

end
end WeakUnits.Geometry.Localization
