module
public import Geometry.DerivedRectangleTheorem
public import WeakUnits.RectangularFaces

@[expose] public section

/-! # Derived rectangular density with the injective replacement criterion -/
namespace WeakUnits.Geometry.DerivedDensity
open CategoryTheory MonoidalClosed
open Theta.Positive Theta.Positive.PureSite.Direct Sites
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- The weak arrows in either presheaf category are objectwise
Kan–Quillen weak equivalences, with no fibrancy condition on the inputs. -/
def pointwise (J : Type) [SmallCategory J] : MorphismProperty (J ⥤ SSet.{0}) :=
  fun _ _ f => ∀ i, ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (pre (f.app i)).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- Injective fibrancy is tested against all objectwise trivial monomorphisms. -/
def Fibrant (T : PositiveDiagram V) : Prop :=
  ∀ {A B : PositiveDiagram V} (i : A ⟶ B), Mono i →
    pointwise _ i → ∀ p : A ⟶ T, ∃ q : B ⟶ T, i ≫ q = p

abbrev res (L : Index V W) : PositiveDiagram W ⥤ PositiveDiagram V :=
  (Functor.whiskeringLeft _ _ _).obj (index L).op

abbrev ran (L : Index V W) : PositiveDiagram V ⥤ PositiveDiagram W :=
  Functor.ran (H := SSet.{0}) (index L).op

abbrev adj (L : Index V W) : res L ⊣ ran L :=
  (index L).op.ranAdjunction SSet.{0}

/-- Applied to the inert globe inclusion, this is the Segal condition.
Applied to the rectangular functor, it is the derived density conclusion. -/
def Dense (L : Index V W) (F : PositiveDiagram W) : Prop :=
  ∃ (T : PositiveDiagram V) (u : (res L).obj F ⟶ T),
    Mono u ∧ pointwise _ u ∧ Fibrant T ∧
    pointwise _ ((adj L).unit.app F ≫ (ran L).map u)

/-- A single derived adjunction works for the whole class of diagrams.
The equation identifies its unit through the two comparisons. -/
def AtLocalization (L : Index V W) (S : PositiveDiagram W → Prop)
    (P : MorphismProperty (PositiveDiagram W)) (Q : MorphismProperty (PositiveDiagram V)) :
    Prop :=
  ∃ (R : P.Localization ⥤ Q.Localization) (G : Q.Localization ⥤ P.Localization)
    (e : P.Q ⋙ R ≅ res L ⋙ Q.Q) (α : ran L ⋙ P.Q ⟶ Q.Q ⋙ G) (a : R ⊣ G),
    G.IsRightDerivedFunctor α Q ∧
    (∀ (E : Type 1) [Category.{1} E] (H : P.Localization ⥤ E),
      (G ⋙ H).IsRightDerivedFunctor (Functor.whiskerRight α H ≫
        (Functor.associator Q.Q G H).hom) Q) ∧
    (∀ F, a.unit.app (P.Q.obj F) ≫ G.map (e.hom.app F) =
      P.Q.map ((adj L).unit.app F) ≫ α.app ((res L).obj F)) ∧
    ∀ F, S F → IsIso (a.unit.app (P.Q.obj F)) ∧
      ∀ X, Function.Bijective (R.map : (X ⟶ P.Q.obj F) → (R.obj X ⟶ R.obj (P.Q.obj F)))

def Recovery (L : Index V W) (S : PositiveDiagram W → Prop) : Prop :=
  (∀ F, S F → Dense L F) ∧ AtLocalization L S (pointwise _) (pointwise _)

private theorem pointwise_eq (W : Wide C) : pointwise (Pos W)ᵒᵖ = SiteKan.weak W := by
  funext F G f
  exact propext (SiteKan.weak_iff f).symm

/-- Any chosen injective resolution gives the same test. Compare it with
the functorial one by lifting along the chosen trivial monomorphism. -/
private theorem dense_iff (L : Index V W) (F : PositiveDiagram W) :
    Dense L F ↔ Right.satisfies L F := by
  let A := (Right.restrictDiagram L).obj F
  let B := (Inert.resolve V).obj A
  let j : A ⟶ B := (Inert.unit V).app A
  constructor
  · rintro ⟨T,u,m,w,h,k⟩
    obtain ⟨q,e⟩ := (Inert.resolved A) u m w j
    have qw : Extension.objectwise q := by
      intro i K t
      refine Pasting.KanTest.cancel_left ((SiteKan.weak_iff u).mpr w i) ?_ t
      rw [← extract_comp,← NatTrans.comp_app,e]
      exact SiteKan.resolves A i
    have qr := Right.standard_weak L q qw h (Inert.resolved A)
    have ur := (SiteKan.weak_iff ((adj L).unit.app F ≫ (ran L).map u)).mpr k
    change Extension.objectwise (SiteKan.mapToRan L F)
    rw [SiteKan.transpose_unit]
    change Extension.objectwise ((adj L).unit.app F ≫ (ran L).map j)
    rw [← e,Functor.map_comp,← Category.assoc]
    intro i K t
    erw [NatTrans.comp_app,extract_comp]
    exact Pasting.KanTest.comp (ur i) (qr i) t
  intro h
  refine ⟨B,j,Inert.unit_mono A,Inert.unit_weak A,Inert.resolved A,?_⟩
  apply (SiteKan.weak_iff _).mp
  change SiteKan.weak W ((SiteKan.strict L).unit.app F ≫
    (Right.standard L).map ((Inert.unit V).app ((Right.restrictDiagram L).obj F)))
  rw [← SiteKan.transpose_unit]
  exact h

private theorem recovery (L : Index V W) (S : PositiveDiagram W → Prop)
    (h : ∀ F, S F → Right.Computation L F) : Recovery L S := by
  refine ⟨fun F s => (dense_iff L F).mpr (h F s).comparison,?_⟩
  rw [pointwise_eq,pointwise_eq]
  let P := (SiteKan.weak W).Q
  let Q := (SiteKan.weak V).Q
  exact ⟨SiteKan.restrict L P Q,SiteKan.ran L P Q,SiteKan.restrictIso L P Q,
    SiteKan.comparison L P Q,SiteKan.adj L P Q,SiteKan.right L P Q,
    fun _ _ H => SiteKan.right_post L P Q H,SiteKan.unit_app L P Q,
    fun F s => SiteKan.dense_target L P Q F (h F s)⟩

/-- Lemma 7.2. Both sites are tested for every simplicial presheaf.
In each hypothesis the Segal map uses only the inert faces of globes. -/
theorem lemma_7_2 (n : ℕ) :
    Nonempty (Grid.standard n).Faces ∧
    ∀ A : (Grid.standard n).Faces,
      Recovery (Grid.standard n).row
        (fun F => Dense A.balls.root ((index A.allFaces).op ⋙ F)) ∧
      Recovery A.pureRows
        (fun F => Dense A.pureBalls ((index A.pureFaces).op ⋙ F)) := by
  refine ⟨Grid.includes n,?_⟩
  rw [Grid.standard_eq]
  intro A
  rw [A.unique (Grid.canonical n)]
  constructor
  · exact recovery _ _ (fun F s => (lemma_7_2_intrinsic n).1 F ((dense_iff _ _).mp s))
  exact recovery _ _ (fun F s => (lemma_7_2_intrinsic n).2 F ((dense_iff _ _).mp s))

end
end WeakUnits.Geometry.DerivedDensity
