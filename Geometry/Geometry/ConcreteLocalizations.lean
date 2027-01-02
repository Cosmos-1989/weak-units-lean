module
public import Geometry.SelectedDiagramConsequences
public import WeakUnits.DiscreteComparison
public import WeakUnits.SingleThetaSection

@[expose] public section

/-! # Localization results with the source and target specified

The two composite comparisons here are conclusions. In particular no
comparison of diagrams or localization data is requested from the caller.
The same labelled functor and the same section work at every stage.
-/
namespace WeakUnits.Geometry.DiagramCriterion
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Wreath
open Ordinary (RelFun Change)
open Cells.Algebraic (source)
open Theta.Direct (spaces)
open Tamsamani (DetectsWeak)
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets)
noncomputable section
open CategoryTheory MonoidalClosed Categories MonoidalCategory
open Ordinary (Relative)
open SimplicialHo (diagrams)
open Joyal.Marked (Inverts inverting inclusion)
open WeakUnits.Geometry.Localization (original)
variable {C D : Relative.{1,0}} {X Y : SSet.{1}}

/-- Invertible transformations use the two distinct vertices of the walking isomorphism. -/
def AlongIso (f g : X ⟶ Y) : Prop :=
  ∃ H : SimplicialHo.interval ⊗ X ⟶ Y,
    SimplicialHo.atBit X (Fin.last 0).castSucc ≫ H = f ∧
    SimplicialHo.atBit X (Fin.last 1) ≫ H = g

def TwoSided (p : X ⟶ Y) (q : Y ⟶ X) :=
  AlongIso (𝟙 X) (p ≫ q) ∧ AlongIso (𝟙 Y) (q ≫ p)

/-- The right side of restriction contains all simplices on the inverting functors. -/
def Presents (C : Relative.{1,0}) (i : original C ⟶ X) :=
  X.Quasicategory ∧ Inverts (arrowsOf (weak C)) i ∧
    ∀ (T : SSet.{1}) [T.Quasicategory],
      ∃ (r : diagrams X T ⟶ inverting (arrowsOf (weak C)) T)
        (s : inverting (arrowsOf (weak C)) T ⟶ diagrams X T),
        r ≫ inclusion (arrowsOf (weak C)) T = (pre i).app T ∧ TwoSided r s

/-- Existence with strict squares and independence of both localization maps. -/
def Localizes (F : RelFun C D) (G : RelFun D C) :=
  (∃ (K L : SSet.{1}) (i : original C ⟶ K) (j : original D ⟶ L) (p : K ⟶ L) (q : L ⟶ K),
    Presents C i ∧ Presents D j ∧ i ≫ p = onNerve F ≫ j ∧ j ≫ q = onNerve G ≫ i ∧ TwoSided p q) ∧
  ∀ {K L : SSet.{1}} {i : original C ⟶ K} {j : original D ⟶ L},
    Presents C i → Presents D j →
    (∃ p, AlongIso (i ≫ p) (onNerve F ≫ j)) ∧ (∃ q, AlongIso (j ≫ q) (onNerve G ≫ i)) ∧
      ∀ {p q}, AlongIso (i ≫ p) (onNerve F ≫ j) → AlongIso (j ≫ q) (onNerve G ≫ i) → TwoSided p q

theorem twoSided_iff (p : X ⟶ Y) (q : Y ⟶ X) :
    TwoSided p q ↔ SimplicialHo.Inverses p q :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.unit,h.counit⟩⟩

theorem presents_iff {i : original C ⟶ X} : Presents C i ↔ Universal (weak C) i := by
  simp only [Presents,twoSided_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.target,h.arrows,h.restriction⟩⟩

theorem localizes_iff {F : RelFun C D} {G : RelFun D C} :
    Localizes F G ↔ Realizes F G ∧ AnyModels F G := by
  simp only [Localizes,presents_iff,twoSided_iff]
  rfl

/-- Theorems 1.1 and 1.2 and Lemma 13.1. One labelled realization with a relative section. -/
theorem theta_localization :
    ∃ (F : RelFun source (spaces 4)) (Q : RelFun (spaces 4) source),
      Theta.Direct.Labelled F ∧ DetectsWeak F ∧ DetectsWeak Q ∧
      Localizes F Q ∧ OrdinaryModels F Q ∧
      (∃ (a : ∀ X, (spaces 4).Hom (F.obj (Q.obj X)) X) (b : ∀ X, (spaces 4).Hom X (F.obj (Q.obj X))),
        (∀ X, (spaces 4).weak (a X) ∧ (spaces 4).weak (b X)) ∧
        (∀ X, Theta.Direct.Interval ((a X).thenMap (b X)) (Theta.Transform.id _) ∧
          Theta.Direct.Interval ((b X).thenMap (a X)) (Theta.Transform.id _)) ∧
        ∀ {X Y} (f : (spaces 4).Hom X Y),
          Theta.Direct.Interval ((F.map (Q.map f)).thenMap (a Y)) ((a X).thenMap f) ∧
          Theta.Direct.Interval (f.thenMap (b Y)) ((b X).thenMap (F.map (Q.map f)))) ∧
      ∃ (H : RelFun (spaces 4) (spaces 4)) (p : Change H (Q.follow F)) (q : Change H (.identity _)),
        (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧
          ∀ X t, Pasting.TrivialFibration ((q.val X).val t) := by
  obtain ⟨F,Q,l,a,b,h,_,z⟩ := Theta.Direct.strict_theta
  obtain ⟨_,r,m,o⟩ := compare h
  exact ⟨F,Q,l,a,b,localizes_iff.mpr ⟨r,m⟩,o,z,(Theta.Direct.trivial_spans _ _).mp (.rev h.2)⟩

/-- Proposition 15.1. The comparison at every finite height, including zero, with its natural maps. -/
theorem tuple_localization (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Localizes F G ∧ OrdinaryModels F G ∧
      Nonempty (Change (.identity _) (F.follow G)) ∧
      ∃ L H : RelFun (models n) (models n),
        Nonempty (Change (.identity _) L) ∧ Nonempty (Change H L) ∧ Nonempty (Change H (G.follow F)) := by
  obtain ⟨F,G,a,b,⟨u⟩,L,H,⟨v⟩,⟨w⟩,⟨r⟩⟩ := Tamsamani.proposition_diagrams n
  have k : Ordinary.Zigzag (.identity _) (F.follow G) := .step u
  have l : Ordinary.Zigzag (.identity _) (G.follow F) :=
    .join (.step v) (.join (.rev (.step w)) (.step r))
  obtain ⟨_,p,q,e⟩ := compare (F := F) (G := G) ⟨fun _ x => k.pre x,l⟩
  exact ⟨F,G,a,b,localizes_iff.mpr ⟨p,q⟩,e,⟨u⟩,L,H,⟨v⟩,⟨w⟩,⟨r⟩⟩

/-- Corollary 15.2. One naturally labelled pair gives both ordinary and higher equivalences. -/
theorem corollary_localization :
    ∃ (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source),
      Tamsamani.Named.Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧
      Localizes F G ∧ OrdinaryModels F G := by
  obtain ⟨F,G,l,a,b,h,_⟩ := Tamsamani.Named.labelled_corollary
  obtain ⟨_,r,m,o⟩ := compare h
  exact ⟨F,G,l,a,b,localizes_iff.mpr ⟨r,m⟩,o⟩

end
end WeakUnits.Geometry.DiagramCriterion
