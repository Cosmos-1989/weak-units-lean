module
public import Geometry.ArrowFunctoriality
public import Geometry.LocalizedInverseChoices

@[expose] public section

/-! # Mapping complexes of arbitrary diagrams in equivalent quasicategories -/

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

open SegalFibre (Detected)
open SimplicialHo (Pair)

/-- This records the induced maps on arrow spaces and on all fixed-vertex
simplex spaces. The former use the two endpoints separately. -/
structure OnFibres (p : X ⟶ Y) : Prop where
  categorical : Categorical p
  arrows : ∀ a b, Detected (onPair p a b)
  simplices : ∀ {m : ℕ} (v : Vertices X m), Detected (applyMap p v)

theorem onFibres [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (h : Categorical p) :
    OnFibres p :=
  ⟨h,fun a b => onPair_detected p a b h,fun v => applyMap_detected h v⟩

structure OnDiagrams (p : X ⟶ Y) : Prop extends OnFibres p where
  diagramsIn : ∀ K : SSet.{1}, OnFibres ((ihom K).map p)
  diagramsOut : ∀ T : SSet.{1}, T.Quasicategory → OnFibres ((pre p).app T)

theorem onDiagrams [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (h : Categorical p) :
    OnDiagrams p where
  toOnFibres := onFibres h
  diagramsIn K := onFibres (h.onSources K)
  diagramsOut T t := by
    let _ := t
    exact onFibres (h.onTargets T)

theorem diagram_pair {p : X ⟶ Y} {q : Y ⟶ X} (e : Pair p q) :
    OnDiagrams p ∧ OnDiagrams q := by
  let _ := e.source
  let _ := e.target
  exact ⟨onDiagrams e.toInverses.categorical, onDiagrams e.swap.toInverses.categorical⟩

end
end WeakUnits.Geometry.Rectangular
