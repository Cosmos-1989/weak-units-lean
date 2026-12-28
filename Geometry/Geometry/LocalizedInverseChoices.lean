module
public import Geometry.ArbitraryLocalization

@[expose] public section

/-! # The two prescribed functors are inverse for all choices of extension -/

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

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem canonical_square (F : RelFun C D) :
    OverFunctor F (quasiUnit C) (quasiUnit D) (inducedQuasi F) := by
  unfold OverFunctor
  rw [quasiUnit_natural]
  exact Related.refl _

theorem unit_on_nerve (a : IsLocalization (marked C) i)
    (k : Related (𝟙 (quasi C)) (inducedQuasi F ≫ inducedQuasi G)) :
    Related i (originalMap F ≫ originalMap G ≫ i) := by
  let _ := isQuasi C
  obtain ⟨r,e,_⟩ := from_canonical a
  have t := Joyal.related_pre k (quasiUnit C)
  rw [Category.comp_id] at t
  have u := SimplicialHo.paste (canonical_square F) (canonical_square G)
  have v := Joyal.related_post (t.trans u) r
  rwa [e, Category.assoc, Category.assoc, e] at v

theorem unit_on_localization (a : IsLocalization (marked C) i)
    (k : Related (𝟙 (quasi C)) (inducedQuasi F ≫ inducedQuasi G))
    (u : OverFunctor F i j p) (v : OverFunctor G j i q) :
    Related (𝟙 X) (p ≫ q) := by
  let _ := a.target
  apply a.uniqueness
  rw [Category.comp_id]
  exact (unit_on_nerve a k).trans (SimplicialHo.paste u v).symm

theorem Comparison.independent (d : Comparison F G) (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j)
    (u : OverFunctor F i j p) (v : OverFunctor G j i q) : Pair p q :=
  ⟨⟨unit_on_localization a d.quasi.witness.unit u v,
    unit_on_localization b d.quasi.witness.counit v u⟩,a.target,b.target⟩

end
end WeakUnits.Geometry.Localization
