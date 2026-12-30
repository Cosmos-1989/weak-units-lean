module
public import Geometry.NerveFamilies

@[expose] public section

/-! # Simultaneous localization of a whole nerve of weak comparisons -/
namespace WeakUnits.Geometry.Joyal.Nerves
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open Joyal.Marked
open SimplicialHo (Related diagrams)
noncomputable section
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}
    {A B T : SSet.{1}} {i : nerve C ⟶ A} {j : nerve D ⟶ B}
open MonoidalClosed SimplicialHo
open Joyal.Marked (sliceAt)
open CategoryTheory.ComposableArrows (mk₀ mk₁)
variable {I : Type 1} [Category.{1} I] (H : I ⥤ C × D ⥤ E)
variable {l : nerve E ⟶ T} [T.Quasicategory]
theorem family_edge (v : Inverts (mark U) l) {x y : I} (p : x ⟶ y)
    (h : ∀ c, U ((H.map p).app c)) :
    IsoEdge (X := diagrams (nerve C ⊗ nerve D) T) ((family H l).app (op ⦋1⦌) (mk₁ p)) := by
  apply (pointwise _).mpr
  rintro ⟨a,b⟩
  obtain ⟨c,rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨d,rfl⟩ := nerveEquiv.symm.surjective b
  have e := evaluate_at (total H ≫ l) (mk₁ p) (mk₀ c,mk₀ d)
  have r := congrArg (l.app (op ⦋1⦌)) (at_arrow H p c d)
  exact (show IsoEdge (X := T) _ from (e.trans r).symm ▸ v _ (h (c,d)))

theorem family_restrict (a : ExtensionTest (mark W) i) (b : ExtensionTest (mark V) j)
    [W.ContainsIdentities] [V.ContainsIdentities] (l : nerve E ⟶ T)
    (d : ∀ x, Inverts (boxes (mark W) (mark V)) (Nerves.evaluate (H.obj x) ≫ l)) :
    ∃ r : nerve I ⟶ diagrams (A ⊗ B) T,
      r ≫ (pre (i ⊗ₘ j)).app T = family H l := by
  let m := boxes (mark W) (mark V)
  have e : ∀ z, selected m T ((family H l).app _ z) := by
    intro z
    obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective z
    exact (congrArg (selected m T) (family_vertex H l x)).mpr
      ((Marked.vertex m _).mpr (d x))
  have u := a.product b (reflexive W) (reflexive V)
  obtain ⟨r,k⟩ := u.families (fullLift (family H l) e)
  refine ⟨r,?_⟩
  rw [← restrict_inclusion u.arrows,← Category.assoc,k]
  rfl

theorem family_local_edge (a : IsLocalization (mark W) i) (b : IsLocalization (mark V) j)
    [W.ContainsIdentities] [V.ContainsIdentities] (v : Inverts (mark U) l)
    {r : nerve I ⟶ diagrams (A ⊗ B) T}
    (e : r ≫ (pre (i ⊗ₘ j)).app T = family H l)
    {x y : I} (p : x ⟶ y) (h : ∀ c, U ((H.map p).app c)) :
    IsoEdge (X := diagrams (A ⊗ B) T) (r.app (op ⦋1⦌) (mk₁ p)) := by
  apply pre_reflects (a.product b (reflexive W) (reflexive V))
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌)) (mk₁ p)
  exact (congrArg (IsoEdge (X := diagrams (nerve C ⊗ nerve D) T)) w).mpr
    (family_edge H v p h)

end
end WeakUnits.Geometry.Joyal.Nerves
