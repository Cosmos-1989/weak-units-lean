module
public import Geometry.QuasiWordSquare
public import Geometry.DetectEquivalences

@[expose] public section

/-! # Functor quasicategories of the localizations and the exact marking criterion -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}

open SegalFibre (Detected detect)
open Tamsamani
open Bisimplicial.Ho (action arrow obj arrows)

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open SimplicialHo (Inverses Categorical)
open Underlying (byMap parameter)

open SimplicialHo (Pair diagrams)
open MonoidalClosed

def FunctorComparison (F : RelFun C D) (G : RelFun D C) :=
  Pair (inducedQuasi F) (inducedQuasi G) ∧
  (∀ T : SSet.{1}, T.Quasicategory →
    Pair ((pre (inducedQuasi F)).app T) ((pre (inducedQuasi G)).app T)) ∧
  (∀ K : SSet.{1}, Pair ((ihom K).map (inducedQuasi F)) ((ihom K).map (inducedQuasi G)))

theorem Comparison.functors (e : Comparison F G) : FunctorComparison F G := by
  have t : Pair (inducedQuasi F) (inducedQuasi G) :=
    ⟨e.quasi.witness,e.quasi.source,e.quasi.target⟩
  exact ⟨t, fun T h => @Inverses.restrict _ _ _ _ t.toInverses T h, t.maps⟩

theorem theorem_1_2_functors : FunctorComparison (Sites.realize 4) Sites.choose :=
  Sites.theorem_1_2.functors

theorem proposition_15_1_functors (n : ℕ) :
    FunctorComparison (Multi.Global.forward n) (Multi.D n) :=
  (Multi.Global.proposition_15_1 n).functors

theorem corollary_15_2_functors :
    FunctorComparison ((Multi.realize 4).follow (Multi.D 4))
      ((Multi.Global.forward 4).follow Multi.choose) :=
  Multi.Global.corollary_15_2.functors

omit [(weak C).IsMultiplicative] in
theorem localized_edge {x y : (quasi C) _⦋0⦌} (f : (quasi C).Edge x y) :
    MG.Weak (CSS.presentation C) f.edge ↔ IsIso (SSet.HomotopyCategory.homMk f) :=
  Underlying.weak_iff (CSS.isComplete C) f

open SSet (coherentIso) in
theorem marked_coherent {x y : (CategoryTheory.nerve (Base C)) _⦋0⦌}
    (e : (CategoryTheory.nerve (Base C)).Edge x y)
    (h : MG.marks C (string e.edge)) :
    ∃ t : coherentIso ⟶ quasi C,
      t.app _ coherentIso.hom.edge = (e.map (quasiUnit C)).edge := by
  let _ := isQuasi C
  exact (Joyal.coherent_iff _).mp (invert_marks e h)

end
end WeakUnits.Geometry.Localization
