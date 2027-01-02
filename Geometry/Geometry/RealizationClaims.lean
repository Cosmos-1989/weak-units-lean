module
public import Geometry.SelectedComponentProducts
public import Geometry.QuasiRectangleTheorem
public import Geometry.RecursiveCylinder
public import Geometry.MarkedNaturalComparisons
public import Geometry.BoundaryCoverage
public import WeakUnits.DefinitionSevenSource
public import WeakUnits.SuccessiveRecognition
public import WeakUnits.SuccessiveUnitTest
public import WeakUnits.ZeroRealization

@[expose] public section

/-! # Representation, realization, recognition and the intrinsic unit test -/

namespace WeakUnits.Paper

open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Globular (Model Arrow)
open Realization (Pointwise)
open Theta.Direct (Interval)

section Representation
open Geometry.Sites.Skeleton.Selection (Parts label)
open Geometry.Sites.Skeleton
open StrictTower.Globes (Joins)
open Rewriting.Construction (Representative)

/-- One set of operations gives the top products, recursive units and the
successive completion. The comparison with the input has both inverse laws. -/
def item_1_1 : Prop :=
  ∀ (X : Pre (theta 4)), Outer.CompleteSegal X → (topRim 3).ZeroFibres X →
    ∃ V : Representative X,
      let S := V.model
      Fibres.Strict (P := (objects S.O).next.P) (Y := S.one.X) S.one.op ∧
      Fibres.Strict (P := S.one.next.P) (Y := S.two.X) S.two.op ∧
      Fibres.Strict (P := S.two.next.P) (Y := S.three.X) S.three.op ∧
      Fibres.Strict (P := S.three.next.P) (Y := S.four.X) S.four.op ∧
      (∃ φ : ∀ p, S.four.X p ≃ Parts V p,
        ∀ {i : Fin 4} {p q r} (g : S.three.Join i p q r) x y z,
          S.four.op g x y = z ↔
            Joins 4 4 i.val (Prescribed.nerve V.tower.map)
              (label V p (φ p x)) (label V q (φ q y)) (label V r (φ r z))) ∧
      Tower.Tensor.Functorial (FourNerve.tower S) ∧
      ∃ h : (FourNerve.tower S).Recursive,
        let R := Globular.recursive (⟨FourNerve.tower S,h⟩ : Model 4)
        ∃ (f : Transform R.obj X) (g : Transform X R.obj),
          Pointwise f ∧ Pointwise g ∧
          Interval (f.thenMap g) (Transform.id _) ∧
          Interval (g.thenMap f) (Transform.id _)
end Representation

section Definition
open Tower.Tensor (Functorial Preserves Binary WeakUnit)
open Tower.Coord (equivalent head)
open Globular.Ground (carrier asModel underlying)

/-- The set case, recursive object and arrow conditions, and the DK
test on realized homs. No unit or selector is chosen as part of an object. -/
def item_7_1 : Prop :=
  (∀ X : Type, carrier (asModel X) = X) ∧
  (∀ A : Model 0, asModel (carrier A) = A) ∧
  (∀ A B : Model 0,
    Function.Bijective (underlying (A := A) (B := B)) ∧
    ∀ f : Arrow A B, (f.read.DK ↔ Function.Bijective (underlying f)) ∧
      (Pointwise (Globular.Ground.send f) ↔ Function.Bijective (underlying f))) ∧
  (∀ (w d n : Nat) (h : d < w) (B : Type) (S : Signature B d w) (A : Layer S)
      (U : Tower w A.next n),
    ((Tower.step h A U).Recursive ↔ Functorial U ∧
      (∀ a (x y z : A.X a), Preserves (Tower.Tensor.comp h U x y z)) ∧
      ∀ a (D : Binary h U a) (x : A.X a), ∃ p : Cells.Hom U.layer x x, WeakUnit D p) ∧
    (∀ a (D : Binary h U a) (x : A.X a) (p : Cells.Hom U.layer x x),
      WeakUnit D p ↔
        equivalent U (bd x x) (U.layer.op (high h x x x) p p) p ∧
        (∀ y t, Pasting.HEquiv (Tower.Tensor.lambda D p y t)) ∧
        (∀ y t, Pasting.HEquiv (Tower.Tensor.rho D p y t))) ∧
    ∀ (C : Type) (T : Signature C d w) (A' : Layer T) (V : Tower w A'.next n)
      (f : FaceMap S T) (p : Step f A A') (q : Tower.Strict p.next U V),
      Functorial (Tower.step h A U) → Functorial (Tower.step h A' V) →
      let F := Tower.Strict.step (h := h) p q
      (F.Marked ↔
        (∀ a (D : Binary h U a) (D' : Binary h V (f.map a))
          (x : A.X a) (e : Cells.Hom U.layer x x), WeakUnit D e →
            ∃ u : Cells.Hom V.layer (p.val a x) (p.val a x),
              WeakUnit D' u ∧ equivalent V _ ((head q).val _ e) u) ∧ Preserves q) ∧
      (Preserves F → (F.DK ↔
        (∀ a y, ∃ x, equivalent (Tower.step h A' V) (f.map a) (p.val a x) y) ∧
        ∃ m : q.Marked, ∀ a (x y : A.X a),
          Pointwise (Tower.Strict.Marked.action m (bd x y))))) ∧
  (∀ (A B : DefinitionSeven.Structure) (f : DefinitionSeven.Arrow A B),
    (Ordinary.EssentiallySurjective f.property.ordinary ↔
      ∀ y : B.val.O, ∃ x : A.val.O, FourNerve.Recursive.same₀ B.val .unit (f.val.obj x) y) ∧
    (StrictMap.Weak f.val ↔ Ordinary.EssentiallySurjective f.property.ordinary ∧
      ∃ m : Labels.Preserves (FourNerve.onFirst f.val) (FourNerve.D₁ A.val) (FourNerve.D₁ B.val),
        Labels.EquivAll m))
end Definition

section KanExtensions
open CategoryTheory
open Geometry Geometry.Sites
open Geometry.Sites.SiteKan.Quasi
open scoped WeakUnits.Geometry.Sites.PureAmbient

/-- The unit of derived restriction and right extension is an equivalence
at every shape, on the full positive site and on the pure site. -/
def item_7_2 : Prop :=
  ∀ n : ℕ,
    (Geometry.Localization.Derived.Right (resolveUnit (Rect.axes n))
      (strictRan (Rect.rho n)) (ran (Rect.rho n)) ∧
     SimplicialHo.Related
       (SiteKan.Quasi.inclusion (Right.segal (d := n)))
       (SiteKan.Quasi.inclusion (Right.segal (d := n)) ≫
         restriction (Rect.rho n) ≫ ran (Rect.rho n)) ∧
     ∀ F : Sites.PositiveDiagram (site n), Right.segal F →
       ∀ i, Standard.Equivalence (((Right.totalUnit (Rect.rho n)).app F).app i)) ∧
    (Geometry.Localization.Derived.Right (resolveUnit (Rect.axes n))
      (strictRan (PureSite.rectangles n)) (ran (PureSite.rectangles n)) ∧
     SimplicialHo.Related
       (SiteKan.Quasi.inclusion (Right.pureSegal (d := n)))
       (SiteKan.Quasi.inclusion (Right.pureSegal (d := n)) ≫
         restriction (PureSite.rectangles n) ≫ ran (PureSite.rectangles n)) ∧
     ∀ F : Sites.PositiveDiagram (PureSite.arrows n), Right.pureSegal F →
       ∀ i, Standard.Equivalence (((Right.totalUnit (PureSite.rectangles n)).app F).app i))

/-- The same ordinary left extension both preserves monos and computes
the absolute left derived functor. Its bar comparison is fibrewise. -/
def item_7_3 : Prop :=
  ∀ n : ℕ,
    let L := Sites.Extension.standard (site n)
    (∀ F : Sites.PositiveDiagram (site n),
      (L.obj F).IsLeftKanExtension (Sites.Extension.standardUnit F)) ∧
    (∀ (F G : Sites.PositiveDiagram (site n)) (u : F ⟶ G), Mono u → Mono (L.map u)) ∧
    Geometry.Localization.Derived.Left (extend (site n)) (lan (Forms.thetaForms n)) ∧
    ∀ (F : Sites.PositiveDiagram (site n)) i,
      Fibrewise.Universal (Sites.Extension.component (Forms.thetaForms n) F i)
end KanExtensions

section Realization
open CategoryTheory
open Geometry.Sites Geometry.Sites.MarkedCompletion
open Geometry.Sites.MarkedCompletion.GlobularCylinder
open Geometry.Sites.MarkedCompletion.Bivariant
open Geometry.Sites.MarkedCompletion.GlobularCylinder.Recursive (leg act)

/-- The cylinder construction, its natural labelling, the comparison
with successive completion, the three marked mapping spaces and DK. -/
def item_7_4 : Prop :=
  ∀ n : ℕ,
    (toPositive n ≫ toPure n ≫ toRectangles n = projection n ≫ directly n) ∧
    (∀ {a b : Pairs n} (u : a ⟶ b),
      (mappings n).map u ≫ (toPositive n).app b = (toPositive n).app a ≫ (positive n).map u ∧
      (positive n).map u ≫ (toPure n).app b = (toPure n).app a ≫ (onPure n).map u ∧
      (onPure n).map u ≫ (toRectangles n).app b =
        (toRectangles n).app a ≫ (onRows n).map u) ∧
    ∀ A : Model n,
      let M := weakUnits A
      let P := Globular.recursive A
      (Complete (completed M) ∧ Truncated (completed M)) ∧
      pointwise _ (leg P) ∧
      (label M).seq (Positive.arrow (site n) (readMap (leg P))) = P.label ∧
      send (marked (Globular.Arrow.id A)) = 𝟙 (completed M) ∧
      (∀ T : Full (theta n), Complete T →
        Equivalent (project M T ≫ derived M T) ∧
        Equivalent (forget M T) ∧ Equivalent (rows M T) ∧
        Equivalent (project M T ≫ derived M T ≫ forget M T) ∧
        Equivalent (project M T ≫ rectangular M T) ∧
        derived M T ≫ forget M T ≫ rows M T = rectangular M T) ∧
      ∀ (B : Model n) (f : Globular.Arrow A B),
        let Q := Globular.recursive B
        (label M).seq (Positive.arrow (site n) (readMap (send (marked f)))) =
          (f.read.onNerve.mor .unit).seq (label (weakUnits B)) ∧
        (pointwise _ (send (marked f)) ↔ f.read.DK) ∧
        component (leg P ≫ act P Q f) = component (send (marked f) ≫ leg Q) ∧
        ∀ (C : Model n) (g : Globular.Arrow B C),
          send (marked (f.seq g)) = send (marked f) ≫ send (marked g)
end Realization

section Recognition
open Geometry.RecognitionTest (send boundaries)
open Cells.Native.Recognition.Rectangular

/-- The coherent label is tested on components of fixed fibres. At zero,
the first two tests combine into a bijection, with no higher boundaries. -/
def item_8_1 : Prop :=
  ∀ (n : ℕ) (S : Globular n) (X : Pre (theta n)), Outer.CompleteSegal X →
    Rect.Multi.Top X → ∀ u : CoherentLabel S X,
    let q := read (single u)
    ((∀ a, Function.Surjective (send q a)) ∧
      (n = 0 → ∀ a, Function.Injective (send q a)) ∧ boundaries S q) ↔
    ∃ h : S.Recursive,
      let P := Globular.recursive (⟨S,h⟩ : Model n)
      Tower.Tensor.Functorial S ∧
      ∃ (f : Transform P.obj X) (g : Transform X P.obj),
        (maps (S.nerve .unit) X).cls
          ((Ran.coherent (Rect.rho n) (S.nerve .unit) (restrict (site n) X)).app
            (P.label.seq (Positive.arrow (site n) f)).plain) = (maps (S.nerve .unit) X).cls u ∧
        Pointwise f ∧ Pointwise g ∧
        Interval (f.thenMap g) (Transform.id _) ∧ Interval (g.thenMap f) (Transform.id _)
end Recognition

section Selectors
open J (walking)
open Enrichment (Operation Vertex Weak times app)
open Globular.Products (onArrows)
open Tower.Coord (head equivalent)

/-- A strict map preserving weak units exists over each specified object. -/
def item_14_1 : Prop :=
  ∀ m : ℕ, m ≤ 3 → ∀ (H : Model m) (e : H.val.layer.X .unit),
    ∃ t : Arrow (walking m) H, Tower.Tensor.Preserves t.read ∧
      ∀ u : (walking m).val.layer.X .unit, (head t.read).val .unit u = e

/-- Only the inner hom models and their operation are assumed. The
translations use the two specified product maps in opposite orders. -/
def item_14_2 : Prop :=
  ∀ m : ℕ, m ≤ 3 → ∀ (O : Type) (H : O → O → Model m)
      (D : Operation H) (x : O) (e : Vertex (H x x)),
    let selects := fun t : Arrow (walking m) (H x x) =>
      ∀ u : Vertex (walking m), app t u = e
    let test := fun t : Arrow (walking m) (H x x) =>
      equivalent (H x x).val .unit (Tower.Coord.read (H x x).val (times D e e))
        (Tower.Coord.read (H x x).val e) ∧
      (∀ y, ((onArrows t (Globular.Arrow.id (H x y))).seq (D.mul x x y)).read.DK) ∧
      (∀ y, ((onArrows (Globular.Arrow.id (H y x)) t).seq (D.mul y x x)).read.DK)
    (∃ t, selects t) ∧
    (Weak D e ↔ ∃ t, selects t ∧ test t) ∧
    (Weak D e ↔ ∀ t, selects t → test t) ∧
    ∀ (P : Globular.Realized.Chosen m) (M : Globular.Realized.Assigned P)
      (h : Globular.Realized.ByLabels M),
      Weak D e ↔
        Enrichment.SuccessiveActions.rep P (times D e e) = Enrichment.SuccessiveActions.rep P e ∧
        (∀ y, Pointwise (Enrichment.SuccessiveActions.precompose h D e y)) ∧
        ∀ y, Pointwise (Enrichment.SuccessiveActions.postcompose h D e y)
end Selectors
end WeakUnits.Paper
