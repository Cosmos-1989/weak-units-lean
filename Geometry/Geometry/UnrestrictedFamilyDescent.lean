module
public import Geometry.LocalizedFamilyLifts
public import Geometry.MarkedFamilyDescent

@[expose] public section

/-! # Arbitrary localization units for a whole nerve of comparison maps -/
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
theorem lift_tests (a : IsLocalization (mark W) i) (b : IsLocalization (mark V) j)
    [W.ContainsIdentities] [V.ContainsIdentities] (l : nerve E ⟶ T)
    (d : ∀ x, Inverts (boxes (mark W) (mark V)) (Nerves.evaluate (H.obj x) ≫ l)) :
    ∃ r : nerve I ⟶ diagrams (A ⊗ B) T,
      Related (r ≫ (pre (i ⊗ₘ j)).app T) (family H l) := by
  apply (a.product b (reflexive W) (reflexive V)).lift_family
  intro z
  obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective z
  exact (congrArg (selected (boxes (mark W) (mark V)) T) (family_vertex H l x)).mpr
    ((Marked.vertex _ _).mpr (d x))

theorem edge_of_lift (a : IsLocalization (mark W) i) (b : IsLocalization (mark V) j)
    [W.ContainsIdentities] [V.ContainsIdentities] (v : Inverts (mark U) l)
    {r : nerve I ⟶ diagrams (A ⊗ B) T}
    (e : Related (r ≫ (pre (i ⊗ₘ j)).app T) (family H l))
    {x y : I} (p : x ⟶ y) (h : ∀ c, U ((H.map p).app c)) :
    IsoEdge (X := diagrams (A ⊗ B) T) (r.app (op ⦋1⦌) (mk₁ p)) := by
  apply pre_reflects (a.product b (reflexive W) (reflexive V))
  exact (related_iff_isoEdge e (mk₁ p)).mpr (family_edge H v p h)

end
end WeakUnits.Geometry.Joyal.Nerves
