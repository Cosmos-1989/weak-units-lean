module
public import Geometry.SinglePureTarget

@[expose] public section

/-! # Existence and recognition of the pure injective replacement in Section 9 -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
variable {C : Theta.Cat} {W : Wide C} {Y : PositiveDiagram W}
theorem at_single {T : Single ⥤ PositiveDiagram W} (h : PositiveFibrant T) :
    Injective (T.obj atOne) := by
  intro A B u m w f
  let i : single A ⟶ single B := (CategoryTheory.Functor.const Single).map u
  let b : single A ⟶ T := {
    app := fun _ => f
    naturality := by
      rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ j
      have d : j = 𝟙 atOne := Subsingleton.elim _ _
      rw [d,(single A).map_id,T.map_id,Category.id_comp,Category.comp_id] }
  obtain ⟨g,e⟩ := h i ((NatTrans.mono_iff_mono_app _).mpr fun _ => m) (fun _ => w) b
  exact ⟨g.app atOne,NatTrans.congr_app e atOne⟩

variable {n : ℕ} {X : Full (theta n)} {Z : PositiveDiagram (PureSite.arrows n)}

structure Replacement (X : Full (theta n)) (Z : PositiveDiagram (PureSite.arrows n)) where
  map : restrictFull X ⟶ Z
  mono : Mono map
  weak : ∀ t, Small.weak (map.app t)
  fibrant : Injective Z

theorem exists_replacement (k : Complete X) :
    ∃ Z : PositiveDiagram (PureSite.arrows n), Nonempty (Replacement X Z) := by
  let T := single (restrictFull X)
  have j : PositiveFibrant (Diagrams.replacement T) :=
    Diagrams.replacement_fibrant (T := T) (fun _ t => Fibrant.values k.1 (op t.unop.val))
  exact ⟨(Diagrams.replacement T).obj atOne,⟨⟨(Diagrams.unit T).app atOne,
    (NatTrans.mono_iff_mono_app _).mp (Diagrams.unit_mono T) atOne,
    Diagrams.unit_weak T atOne,at_single j⟩⟩⟩

abbrev extend (Z : PositiveDiagram W) := Augmented.presheaf (readPositive Z)

def Replacement.presents (r : Replacement X Z) (k : Complete X) :
    Presents (Sites.read X) (extend Z) where
  fibrant := augmented r.fibrant
  compare := Augmented.map (readPositiveMap r.map)
  equivalence t :=
    Pasting.KanTest.detect ((Small.weak_iff _).mp (r.weak (op t)))
      (Site.object_kan ((Sites.fibrant_iff _).mp k.1) t.val)
      (Site.object_kan (augmented r.fibrant) (some t))

end
end WeakUnits.Geometry.Sites.Prescribed
