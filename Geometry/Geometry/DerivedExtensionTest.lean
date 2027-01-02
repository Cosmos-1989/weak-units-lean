module
public import Geometry.CanonicalMarkedNerve
public import Geometry.DiagramLocalizationCriterion
public import Geometry.AbsoluteStrictComparison
public import Geometry.AbsoluteKanDerivation
public import Geometry.WeakKanExtension
public import Geometry.SmallWeakMaps

@[expose] public section

/-! # Absolute derivation of the positive left Kan extension -/
namespace WeakUnits.Geometry.DerivedExtension
open CategoryTheory MonoidalClosed
open Theta (theta)
open Theta.Positive (site)
open Sites (Pos Shape inclusion)
open DiagramCriterion (Universal)
open SimplicialHo (diagrams)
noncomputable section

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- The weak arrows in either presheaf category are objectwise
Kan–Quillen weak equivalences, with no fibrancy condition on the inputs. -/
def pointwise (J : Type) [SmallCategory J] : MorphismProperty (J ⥤ SSet.{0}) :=
  fun _ _ f => ∀ i, ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (pre (f.app i)).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- After any postcomposition, restriction along the source localization
induces a bijection on classes of coherent transformations into the factor.
The equation fixes its restriction to be the given original functor. -/
def Absolute {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (L : A ⥤ B) {X Y : SSet.{1}} (i : nerve A ⟶ X) (j : nerve B ⟶ Y) (p : X ⟶ Y) :=
  i ≫ p = nerveMap L ≫ j ∧
  ∀ (T : SSet.{1}) [T.Quasicategory] (u : Y ⟶ T) (c : (diagrams X T).HomotopyCategory),
    Function.Bijective (fun h : c ⟶ SSet.HomotopyCategory.mk (Joyal.vertices X T (p ≫ u)) =>
      (SSet.mapHomotopyCategory ((pre i).app T)).map h)

/-- The same ordinary left Kan extension has an invertible comparison
with its absolute left derived functor at both levels of localization. -/
def Computes {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (W : MorphismProperty A) (V : MorphismProperty B) (L : A ⥤ B) : Prop :=
  (∃ (G : W.Localization ⥤ V.Localization) (e : W.Q ⋙ G ≅ L ⋙ V.Q),
    G.IsLeftDerivedFunctor e.hom W ∧
      ∀ (E : Type 1) [Category.{1} E] (R : V.Localization ⥤ E),
        (G ⋙ R).IsLeftDerivedFunctor
          ((Functor.associator W.Q G R).inv ≫ Functor.whiskerRight e.hom R) W) ∧
  ∃ (X Y : SSet.{1}) (i : nerve A ⟶ X) (j : nerve B ⟶ Y) (p : X ⟶ Y),
    Universal W i ∧ Universal V j ∧ Absolute L i j p

private theorem descends {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (W : MorphismProperty A) (V : MorphismProperty B)
    [W.IsMultiplicative] [V.IsMultiplicative] (L : A ⥤ B)
    (h : ∀ ⦃F G : A⦄ (f : F ⟶ G), W f → V (L.map f)) : Computes W V L := by
  constructor
  · have w : W.IsInvertedBy (L ⋙ V.Q) := fun _ _ f p =>
      CategoryTheory.Localization.inverts V.Q V _ (h f p)
    let G := CategoryTheory.Localization.lift _ w W.Q
    let e : W.Q ⋙ G ≅ L ⋙ V.Q := CategoryTheory.Localization.fac _ w W.Q
    exact ⟨G,e,KanDerivation.left W W.Q G e.hom,
      fun _ _ R => KanDerivation.left_post W W.Q G e.hom R⟩
  let i := Joyal.Nerves.unit W
  let j := Joyal.Nerves.unit V
  have a := Joyal.Nerves.test W
  have b := Joyal.Nerves.test V
  let _ := b.target
  have k : Joyal.Marked.Inverts (Joyal.Nerves.mark W) (nerveMap L ≫ j) :=
    fun z e => b.arrows ((nerveMap L).app _ z) (h _ e)
  obtain ⟨p,s⟩ := a.extend _ k
  refine ⟨_,_,i,j,p,DiagramCriterion.universal_iff.mpr a.localization,
    DiagramCriterion.universal_iff.mpr b.localization,s,?_⟩
  intro T _ u c
  obtain ⟨_,_⟩ := Joyal.Flow.full_pull a.localization T
  exact (Functor.FullyFaithful.ofFullyFaithful (Joyal.Flow.pull i T)).map_bijective c _

private theorem mult (J : Type) [SmallCategory J] : (pointwise J).IsMultiplicative where
  id_mem _ := fun _ => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    ⟨Pasting.identity _,.refl _,.refl _⟩)
  comp_mem _ _ h k := fun t => (Small.weak_iff _).mpr
    (Pasting.KanTest.comp ((Small.weak_iff _).mp (h t)) ((Small.weak_iff _).mp (k t)))

/-- Lemma 7.3 on the inclusion of all positive maps in the full wreath site. -/
theorem lemma_7_3 (n : ℕ) :
    let I := (Pos (site n))ᵒᵖ
    let J := (Shape (theta n))ᵒᵖ
    let i := (inclusion (site n)).op
    ∃ (L : (I ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0}))
      (η : 𝟭 _ ⟶ L ⋙ (Functor.whiskeringLeft I J SSet.{0}).obj i),
      (∀ F, (L.obj F).IsLeftKanExtension (η.app F)) ∧
      (∀ {F G} (f : F ⟶ G), Mono f → Mono (L.map f)) ∧
      (∀ {F G} (f : F ⟶ G), pointwise I f → pointwise J (L.map f)) ∧
      Computes (pointwise I) (pointwise J) L := by
  let I := (Pos (site n))ᵒᵖ
  let J := (Shape (theta n))ᵒᵖ
  let L := Sites.Extension.standard (site n)
  let _ := mult I
  let _ := mult J
  have a := Sites.Extension.preserves (Theta.Positive.Forms.thetaForms n)
  have w : ∀ ⦃F G : I ⥤ SSet.{0}⦄ (f : F ⟶ G), pointwise I f → pointwise J (L.map f) :=
    fun _ _ f e i => (Small.weak_iff _).mpr
      (Sites.Extension.on_standard (Theta.Positive.Forms.thetaForms n)
        (a := f) (fun j => (Small.weak_iff _).mp (e j)) i)
  refine ⟨L,(inclusion (site n)).op.lanUnit,fun F => inferInstance,?_,fun f => w f,
    descends (pointwise I) (pointwise J) L w⟩
  intro F G f h
  exact (show Mono ((Sites.Extension.standard (site n)).map f) from inferInstance)

end
end WeakUnits.Geometry.DerivedExtension
