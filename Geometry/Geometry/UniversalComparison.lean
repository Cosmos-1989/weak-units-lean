module
public import Geometry.InvertingRestriction

@[expose] public section

/-! # The relative functors act inversely on full quasicategories of inverting functors -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open MonoidalClosed
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

theorem descend_unit {A B P Q : SSet.{1}} {f : A ⟶ B} {g : B ⟶ A} {r : P ⟶ Q} {s : Q ⟶ P}
    {i : A ⟶ P} {j : B ⟶ Q} {k : P ⟶ A} (e : k ≫ i = 𝟙 _)
    (l : i ≫ r = f ≫ j) (v : j ≫ s = g ≫ i) (h : Related (𝟙 A) (f ≫ g)) :
    Related (𝟙 P) (r ≫ s) := by
  have d := Joyal.related_post (Joyal.related_pre h k) i
  rw [Category.comp_id,e,Category.assoc,Category.assoc,← v,← Category.assoc f,← l,
    Category.assoc,← Category.assoc k,e,Category.id_comp] at d
  exact d

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}

theorem Comparison.inverting (d : Comparison F G) (T : SSet.{1}) [T.Quasicategory] :
    Pair (markedPull F T) (markedPull G T) := by
  obtain ⟨s,e,a⟩ := sectionQuasi C T
  obtain ⟨t,r,b⟩ := sectionQuasi D T
  have q := d.functors.2.1 T inferInstance
  exact ⟨⟨descend_unit r (marked_square F T) (marked_square G T) q.unit,
    descend_unit e (marked_square G T) (marked_square F T) q.counit⟩,b.target,a.target⟩

structure LocalizedComparison (F : RelFun C D) (G : RelFun D C) : Prop where
  source : IsLocalization (marked C) (quasiUnit C)
  target : IsLocalization (marked D) (quasiUnit D)
  equivalence : Pair (inducedQuasi F) (inducedQuasi G)
  square : quasiUnit C ≫ inducedQuasi F = originalMap F ≫ quasiUnit D
  inverse_square : quasiUnit D ≫ inducedQuasi G = originalMap G ≫ quasiUnit C
  mapping : ∀ (T : SSet.{1}) [T.Quasicategory], Pair (markedPull F T) (markedPull G T)

theorem Comparison.localizedComparison (d : Comparison F G) : LocalizedComparison F G :=
  ⟨isLocalization _,isLocalization _,d.functors.1,quasiUnit_natural _,quasiUnit_natural _,
    fun T _ => d.inverting T⟩

theorem theorem_1_2_localization : LocalizedComparison (Sites.realize 4) Sites.choose :=
  Sites.theorem_1_2.localizedComparison

theorem proposition_15_1_localization (n : ℕ) :
    LocalizedComparison (Multi.Global.forward n) (Multi.D n) :=
  (Multi.Global.proposition_15_1 n).localizedComparison

theorem corollary_15_2_localization :
    LocalizedComparison ((Multi.realize 4).follow (Multi.D 4))
      ((Multi.Global.forward 4).follow Multi.choose) :=
  Multi.Global.corollary_15_2.localizedComparison

end
end WeakUnits.Geometry.Localization
