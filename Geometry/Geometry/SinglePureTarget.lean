module
public import Geometry.NaturalPureLabels
public import Geometry.PositiveReplacement

@[expose] public section

/-! # Injective replacement of a single target on the unaugmented positive category -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
variable {C : Theta.Cat} {W : Wide C} {Y : PositiveDiagram W}
def Injective (Y : PositiveDiagram W) : Prop :=
  ∀ {A B : PositiveDiagram W} (u : A ⟶ B), Mono u → (∀ t, Small.weak (u.app t)) →
    ∀ f : A ⟶ Y, ∃ g : B ⟶ Y, u ≫ g = f

abbrev Single := Discrete Unit
abbrev atOne : Single := ⟨()⟩
abbrev single (Y : PositiveDiagram W) : Single ⥤ PositiveDiagram W :=
  (CategoryTheory.Functor.const Single).obj Y

theorem injective_iff : Injective Y ↔ PositiveFibrant (single Y) := by
  constructor
  · intro h A B u m w f
    obtain ⟨g,e⟩ := h (u.app atOne) ((NatTrans.mono_iff_mono_app _).mp m _) (w atOne) (f.app atOne)
    let q : B ⟶ single Y := {
      app := fun _ => g
      naturality := by
        rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ i
        have d : i = 𝟙 atOne := Subsingleton.elim _ _
        rw [d,B.map_id,(single Y).map_id,Category.id_comp,Category.comp_id] }
    exact ⟨q,NatTrans.ext (funext fun _ => e)⟩
  intro h A B u m w f
  let i : single A ⟶ single B := (CategoryTheory.Functor.const Single).map u
  obtain ⟨g,e⟩ := h i ((NatTrans.mono_iff_mono_app _).mpr fun _ => m) (fun _ => w)
    ((CategoryTheory.Functor.const Single).map f)
  exact ⟨g.app atOne,NatTrans.congr_app e atOne⟩

theorem augmented (h : Injective Y) :
    InjectiveFibrant (Augmented.presheaf (readPositive Y)) :=
  Diagrams.PositiveFibrant.value (T := single Y) (injective_iff.mp h) atOne

theorem rebuild_positive (Y : PositiveDiagram W) : positive (readPositive Y) = Y :=
  CategoryTheory.Functor.hext (fun i => Small.representation (Y.obj i))
    fun _ _ f => rebuild_arrow (Y.map f)

end
end WeakUnits.Geometry.Sites.Prescribed
