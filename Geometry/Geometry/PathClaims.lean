module
public import Geometry.FreeTowerHomotopies
public import Geometry.RealizedObstructionSubstitution
public import Geometry.RealizedSquareClass
public import Geometry.RealizedPaddingTheorem
public import Geometry.UniversalChangeTheorem
public import Geometry.UniversalRelativeTheorem
public import Geometry.RecursiveDiagramExtension
public import Geometry.InertBinaryTheorem

@[expose] public section

/-! # Paths and strict comparisons in §§9–12

The inputs are pure presentations, maps and homotopies. In the relative problems
the fibre is over the specified path, including its two prescribed endpoint maps.
All realizations and homology groups are taken on the punctured presentation
nerve where the manuscript omits the globe.
-/

namespace WeakUnits.Paper
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Term (Cell presentations)
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Geometry Geometry.Sites
noncomputable section

section Connectivity
open Cells.Native.FreeSource

/-- Lemma 9.1. No choice of a binary parse is part of the data. -/
def item_9_1 : Prop :=
  (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
    ¬ (letters₁ E).generated p →
      PathConnectedSpace (Geometry.space (Bar.nerve (presentations p))) ∧
      ContractibleSpace (Geometry.space (Bar.nerve (presentations p)))) ∧
  (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
    ¬ (letters₂ G).generated p →
      PathConnectedSpace (Geometry.space (Bar.nerve (presentations p)))) ∧
  ∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
    (G : V.Ends → Type) (p : Alphabet.Word (three G)),
    ¬ (letters₃ G).generated p →
      PathConnectedSpace (Geometry.space (Bar.nerve (presentations p)))

end Connectivity

section Obstructions
open Theta.Indexed Theta.Indexed.Computads Theta.Indexed.CellLevel
open Prescribed
open Inert (domain)
open Diagrams.Families (tensorValue tensorMap Fills)
open Term (Step Factor)
open Term.Colimit
open Pasting (Contraction)
open Pasting.Fillers (finish)
open Adjoin

/-- Lemma 9.2. Use the ordinary colimits of the proper parts and all presentations.
The integer r is the truncation bound on the path space, respectively 2, 1, 0. -/
def item_9_2 : Prop :=
  let test := fun {n : ℕ} {P : SetPre (siteCat n)} (p : Cell P) (Y : Pre (siteCat n)) (r : ℕ) =>
    (∃ A : Step p, ∀ q, A.old q ↔ Factor P q p) ∧
    ∀ (A : Step p) (b : Fin 2 → (nerve A.collected ⟶ target Y))
      (a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y),
      (∀ j, embedding A.boundaryPart ≫ b j = time _ j ≫ a) →
      let i := embedding A.boundaryPart
      let ext := ∃ H : tensorValue (nerve A.collected) Δ[1] ⟶ target Y,
        time _ 0 ≫ H = b 0 ∧ time _ 1 ≫ H = b 1 ∧ tensorMap i (𝟙 Δ[1]) ≫ H = a
      ∃ w : Reading A.boundaryPart b a,
        let T := transports A w.ends w.path w.agrees
        ContractibleSpace (Geometry.space T) ∧
        (∃ s : T.obj 0, ∃ c : Contraction (finish s),
          ∃ u : (intermediate A w.ends w.path w.agrees).obj 0,
          let m : Pasting.Map (Bar.nerve (presentations p)) (pathsInFibre s) := obstruction c u
          Pasting.Fillers.Level r (pathsInFibre s) ∧
          (ext ↔ (Geometry.realize m).hom.Nullhomotopic) ∧
          (r = 1 → ∀ v, ext ↔ Holonomy.ZeroAt m v)) ∧
        (∀ {s t : T.obj 0} (c : Contraction (finish s)) (d : Contraction (finish t)),
          ∃ H : ContinuousMap.HomotopyEquiv
              (Geometry.space (pathsInFibre s)) (Geometry.space (pathsInFibre t)),
            ∀ u v, ContinuousMap.Homotopic
              (H.toFun.comp (Geometry.realize (obstruction c u)).hom)
              (Geometry.realize (obstruction d v)).hom) ∧
        (r ≠ 1 → ext) ∧
        (ext → Fills (solutions i b a) ∧ ContractibleSpace (SSet.toTop.obj (solutions i b a)))
  ∀ {X : Full (theta 4)} {Z : Diagrams.Pure}, Complete X → Truncated X → Replacement X Z →
    (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) p, ¬ E.generator p →
      test p (Presents.lower₁ (extend Z)) 2) ∧
    (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out) p,
      ¬ F.generator p → test p (Presents.lower₂ (extend Z)) 1) ∧
    ∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
      (G : Adjoin at₃ F.out) p, ¬ G.generator p → test p (Presents.lower₃ (extend Z)) 0

end Obstructions

section Substitution
open Theta.Attachment
open Term Term.Step
open Pasting (Contraction)
open Pasting.Fillers (finish)
open Pasting.Arc (atEnd)

/-- Remark 9.3. A single transported square works for all cone choices.
In degree two the loop condition is on the composite. The target data stop
at its proper part and require no extension on the substituted term. -/
def item_9_3 : Prop :=
  ∀ {n : ℕ} {P Q : SetPre (siteCat n)} (f : Site.NatMap P Q) (p : Cell P),
    (∀ q, Factor P q p → Factor Q (f.app q) (f.app p)) ∧
    ∀ (A : Step p) (H : Step (f.app p)) (a : ∀ q, A.old q → H.old (f.app q))
      {Y : Pre (siteCat n)} (_k : SegalFibrant (system n) Y)
      (e : Fin 2 → (Theta.Site.space (full H.larger) Y).obj 0)
      (g : (Theta.Site.space H.smaller Y).obj 1)
      (h : ∀ j, (select Y (top H.smaller)).app (e j) = atEnd g j),
      let m := transfer f A H a
      let w := Bar.induced (change f p)
      (∀ {s : (H.transports e g h).obj 0} (c : Contraction (finish s))
        {t : (A.transports (m.endpoints e) (m.oldPath g) (m.match_ends e g h)).obj 0}
        (d : Contraction (finish t)),
        ∃ F : ContinuousMap.HomotopyEquiv (Geometry.space (pathSpace s)) (Geometry.space (pathSpace t)),
          ∀ u v, ContinuousMap.Homotopic
            (F.toFun.comp ((Geometry.realize (obstructionMap c u)).hom.comp (Geometry.realize w).hom))
            (Geometry.realize (obstructionMap d v)).hom) ∧
      (PureSite.Target 2 Y → HasRoutes p → ∀ v : (Bar.nerve (presentations p)).obj 0,
        (∃ s : (H.transports e g h).obj 0, ∃ c : Contraction (finish s),
          ∃ b : (H.choicesSpace e g h).obj 0,
            A.CanExtend (m.endpoints e) (m.oldPath g) ↔
              Holonomy.ZeroAt (w.thenMap (obstructionMap c b)) v) ∧
        (Holonomy.ZeroAt w v →
          A.CanExtend (m.endpoints e) (m.oldPath g) ∧
          ContractibleSpace (Geometry.space (A.paths (m.endpoints e) (m.oldPath g)))))

end Substitution

section Planar
open Cells.Native.FreeSource Cells.Plane Cells.Plane.Band Cells.Plane.Panel
open Wiring.Address

/-- Lemma 10.1. Each punctured presentation itself is a column. The globe
omitted from this category is the one-term string. -/
def item_10_1 : Prop :=
  ∀ {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    (D : Widths U) (p : Alphabet.Word (two G)),
    (¬ Panel.diagram D p → ContractibleSpace (Geometry.space (Bar.nerve (presentations p)))) ∧
    (Panel.diagram D p →
      (∀ x : Term.Presentation p, ∃ a : Division (readDisk p),
        (Picture.ofDivision (p := p) a).actual = x) ∧
      (∀ a b : Division (readDisk p), Division.le a b → Division.le b a → a = b) ∧
      ∃ f : Ordinary.Fun (presentations p) (Division.category (readDisk p)),
      ∃ g : Ordinary.Fun (Division.category (readDisk p)) (presentations p),
        Bar.seq f g = Bar.ident (presentations p) ∧
        Bar.seq g f = Bar.ident (Division.category (readDisk p)) ∧
        ∀ a : Division (readDisk p), g.obj a = (Picture.ofDivision (p := p) a).actual)

section Square
open Cells.Plane.SquareExample
open Geometry.IntegralChains.Example (integers)
open Geometry.IntegralPath.Period (toSingular)

/-- Example 10.2. Send the alternating sum of the four two-edge segments
to the full nerve, then into integral singular homology by the realization unit. -/
def item_10_2 : Prop :=
  let F := Bar.seq (Picture.expand SquareExample.p) (Picture.toActual SquareExample.p)
  let C := SquareExample.loop.image (Bar.induced F)
  let X := Bar.nerve (presentations SquareExample.p)
  let ι := ((IntegralChains.ofClass integers (Pasting.Integral.cls C)) ≫
    toSingular integers X).hom
  Function.Injective SquareExample.vertex ∧
  SquareExample.loop.chain =
    .add (.add (segment false false) (.neg (segment false true)))
      (.add (segment true true) (.neg (segment true false))) ∧
  Function.Injective ι ∧ ι 1 ≠ 0 ∧
  ∃ r : ↥((IntegralChains.singular integers 1).obj (Geometry.space X)) →+ ℤ, ∀ n, r (ι n) = n

end Square

open Cells.Plane.Tiling Cells.Plane.Ribbon Cells.Plane.PathCode Cells.Plane.Paths
open Cells.Plane.Tiling.Wires
open Geometry.IntervalWords

/-- Lemma 10.3. One insertion after separating occurrences, including repeated
labels. Decrease already holds in the first two coordinates of the measure. -/
def item_10_3 : Prop :=
  ∀ {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    (p : Alphabet.Word (two G)), Panel.diagram (widths E) p →
    2 ≤ number (widths E) (readDisk p) →
    ∃ (K : (paths E).Ends → Type) (t : ∀ w, K w → G w) (y : Tile K)
      (j : StringOf (readDisk p) → StringOf y) (R : Amount K) (f : Subst K (Adjoin K))
      (u : Backwards (readDisk p) y t j)
      (i : Pasting.SimpIso (stringNerve (readDisk p)) (stringNerve y))
      (e : (Subst.rename t).act y = readDisk p),
      Names (widths E) (readDisk p) y t ∧
      (∀ {w} (g : K w), Adjoin.Made R g (f.act (Tile.symbol g))) ∧
      i.to = Bar.induced (stringMap u.1) ∧ i.inv = Bar.induced (stringMap (changeOrdered e)) ∧
      (Geometry.realize (i.to.thenMap (Bar.induced (substitute f y)))).hom.Nullhomotopic ∧
      (Geometry.realize (Bar.induced (Term.change f.nerve (disk y)))).hom.Nullhomotopic ∧
      ∀ q, Term.Factor (pureNerve (two (Adjoin K))) q (f.word (disk y)) →
        number (widths E) (readDisk q) < number (widths E) y ∨
        (number (widths E) (readDisk q) = number (widths E) y ∧
          ∃ m n, minimum (widths E) (readDisk q) m ∧ minimum (widths E) y n ∧ m < n)

/-- Lemma 10.4. The nongenerator hypothesis is essential here. -/
def item_10_4 : Prop :=
  ∀ {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    (D : Widths U) (p : Alphabet.Word (two G)), Panel.diagram D p →
    ¬ (letters₂ G).generated p → number D (readDisk p) ≤ 1 →
    ContractibleSpace (Geometry.space (Bar.nerve (presentations p)))

end Planar

section Relative
open Prescribed
open Diagrams (Pure)
open Diagrams.Families (tensorValue Fills)
open Diagrams.Families renaming tensorMap → paramMap
open Inert (domain includePart)
open Theta.Indexed Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Adjoin

/-- Lemma 11.1. Keep the same subfunctor and restore exactly the old path.
Only the first replacement needs the equivalence hypothesis. -/
def item_11_1 : Prop :=
  ∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    {X : Full (theta 4)} {Z : Pure} (k : Complete X) (_z : Truncated X) (u : Replacement X Z)
    {P Q : Four.{0}} (p : plain P ⟶ Z) (q : plain Q ⟶ Z),
    Compares u k p → Compares u k q →
    ∀ (a : StrictMap F.out P) (b : StrictMap F.out Q) (t : F.NewValues a) (s : F.NewValues b),
      F.EquivalentValues a t →
      ∀ (D : Subfunctor (underlying (nerve₄ F.out))) (i : sub (generating₂ E F (extend Z)) ≤ D)
        (g h : tensorValue (domain (generating₂ E F (extend Z))) Δ[1] ⟶ Z),
        embedding (generating₂ E F (extend Z)) ≫ action (on₄ a) ≫ p = time _ 0 ≫ g →
        embedding (generating₂ E F (extend Z)) ≫ action (on₄ b) ≫ q = time _ 1 ≫ g →
        paramMap (includePart (old₂ E F (extend Z))) (𝟙 Δ[1]) ≫ g =
          paramMap (includePart (old₂ E F (extend Z))) (𝟙 Δ[1]) ≫ h →
        (∃ H : tensorValue (domain (piece D)) Δ[1] ⟶ Z,
          time _ 0 ≫ H = embedding (piece D) ≫ action (on₄ (F.replaceFaces a t)) ≫ p ∧
          time _ 1 ≫ H = embedding (piece D) ≫ action (on₄ (F.replaceFaces b s)) ≫ q ∧
          paramMap (includePart (inside i)) (𝟙 Δ[1]) ≫ H = h) →
        ∃ H : tensorValue (domain (piece D)) Δ[1] ⟶ Z,
          time _ 0 ≫ H = embedding (piece D) ≫ action (on₄ a) ≫ p ∧
          time _ 1 ≫ H = embedding (piece D) ≫ action (on₄ b) ≫ q ∧
          paramMap (includePart (inside i)) (𝟙 Δ[1]) ≫ H = g

/-- Theorem 11.2. In each of the three degrees the restriction over each
prescribed generator path has a strict lift and a contractible strict fibre,
on both the whole source and every family closed under proper factors. -/
def item_11_2 : Prop :=
  ∀ {X : Full (theta 4)} {Z : Pure} (k : Complete X) (_t : Truncated X) (r : Replacement X Z)
    {A : Fin 2 → Four.{0}} (p : ∀ j, plain (A j) ⟶ Z), (∀ j, Compares r k (p j)) →
    let solve := fun {D L : Pure} (i : D ⟶ L) (b : Fin 2 → (L ⟶ Z)) =>
      ∀ g : tensorValue D Δ[1] ⟶ Z, (∀ j, i ≫ b j = time D j ≫ g) →
        (∃ H : tensorValue L Δ[1] ⟶ Z, time L 0 ≫ H = b 0 ∧ time L 1 ≫ H = b 1 ∧
          paramMap i (𝟙 Δ[1]) ≫ H = g) ∧
        Fills (solutions i b g) ∧ ContractibleSpace (SSet.toTop.obj (solutions i b g))
    let relative := fun {n : ℕ} {U : SetPre (siteCat n)} {V : Pre (siteCat n)}
        {Y : SetPre (siteCat 4)} (T : Part U) (F : Domains U V Y (extend Z))
        (b : Fin 2 → (nerve Y ⟶ Z)) =>
      solve (embedding (F.part T)) b ∧
      ∀ {W : Cell U → Prop} (d : Term.Closed W),
        solve (includePart ((F.part T).left (F.part (Term.sections d))))
          (fun j => embedding (Computads.region T F d) ≫ b j)
    (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (a : ∀ j, StrictMap E.out (A j)),
      relative (E.base E.edges_atomic) (E.up₁ (extend Z)) (fun j => action (on₄ (a j)) ≫ p j)) ∧
    (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
        (a : ∀ j, StrictMap F.out (A j)),
      relative (F.base (faces_atomic E F)) (up₂ E F (extend Z)) (fun j => action (on₄ (a j)) ≫ p j)) ∧
    ∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
      (G : Adjoin at₃ F.out) (a : ∀ j, StrictMap G.out (A j)),
      relative (G.base (solids_atomic E F G)) (up₃ E F G (extend Z))
        (fun j => action (on₄ (a j)) ≫ p j)

end Relative

section Natural
open Diagrams
open Diagrams.Families
open Theta.Indexed (StrictAction)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Categories (Base)

/-- Lemma 12.1. Both endpoint maps use the given natural comparisons.
The extension and its restriction are equalities of natural transformations. -/
def item_12_1 : Prop :=
  ∀ {J : Type} [Category.{0} J] {Y : J ⥤ Pure}
    (A : Fin 2 → J ⥤ Base DefinitionSeven.source)
    (p : ∀ j, A j ⋙ RecursiveSource.pureNerve ⟶ Y) (h : PositiveFibrant Y)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (Y.obj x)),
    (∀ j, RecursiveSource.Compares h (p j) (u j)) →
    let B := paired (fun j => RecursiveSource.cells (A j)) p
    let lift := fun {D : J → Four.{0}} {M : StrictAction (J := Index J) D}
        (d : Theta.Indexed.Span (J := Index J) B M)
        (q : TestDiagram (Theta.Indexed.View.height₄.source M)) =>
      let i := along q.core.inclusion
      let b := fun j => along (Theta.Indexed.View.height₄.proj (d.leg j)) ≫ p j
      ∀ w : tensorDiagram _ Δ[1] ⟶ Y, (∀ j, i ≫ b j = insertTime _ j ≫ w) →
        (∃ H : tensorDiagram _ Δ[1] ⟶ Y, (∀ j, insertTime _ j ≫ H = b j) ∧
          external i (𝟙 Δ[1]) ≫ H = w) ∧
        Fills (extensionSpace i b w) ∧ ContractibleSpace (SSet.toTop.obj (extensionSpace i b w))
    (∀ {O : J → Type} (E : ∀ x, Adjoin at₁ (onObjectsOnly (O x)))
      {M : StrictAction (J := Index J) (fun x => (E x).out)}
      (d : Theta.Indexed.Span (J := Index J) B M) (m : Theta.Indexed.Computads.Preserves (J := Index J) E M),
      lift (M := M) d (edges (J := Index J) E (Diagrams.extend Y) M m)) ∧
    (∀ {O : J → Type} (E : ∀ x, Adjoin at₁ (onObjectsOnly (O x)))
      (F : ∀ x, Adjoin at₂ (E x).out) {M : StrictAction (J := Index J) (fun x => (F x).out)}
      (d : Theta.Indexed.Span (J := Index J) B M) (m : Theta.Indexed.Computads.Preserves (J := Index J) F M),
      lift (M := M) d (faces (J := Index J) E F (Diagrams.extend Y) M m)) ∧
    ∀ {O : J → Type} (E : ∀ x, Adjoin at₁ (onObjectsOnly (O x)))
      (F : ∀ x, Adjoin at₂ (E x).out) (G : ∀ x, Adjoin at₃ (F x).out)
      {M : StrictAction (J := Index J) (fun x => (G x).out)}
      (d : Theta.Indexed.Span (J := Index J) B M) (m : Theta.Indexed.Computads.Preserves (J := Index J) G M),
      lift (M := M) d (solids (J := Index J) E F G (Diagrams.extend Y) M m)

/-- Lemma 12.2. Identify the region sectionwise, then test the inclusion
against arbitrary simplicial monomorphisms in each fibrant Segal target. -/
def item_12_2 : Prop :=
  ∀ i : Fin 4,
    (∀ {x : Pos (PureSite.arrows 4)} (f : x ⟶ Inert.shape i),
      f ∈ (Inert.regionAt i).obj (op x) ↔ f ∈ (Inert.core i).obj (op x) ∨ low 4 (some x)) ∧
    Mono (Inert.actualInclusion (Inert.regionAt i)) ∧
    ∀ T : Pure, Inert.Injective T → Right.pureSegal T →
      let v := Inert.actualInclusion (Inert.regionAt i)
      ∀ {K L : SSet.{0}} (a : K ⟶ L) [Mono a] (p : tensorValue _ K ⟶ T) (q : tensorValue _ L ⟶ T),
        Families.tensorMap v (𝟙 K) ≫ p = Families.tensorMap (𝟙 _) a ≫ q →
        ∃ H : tensorValue _ L ⟶ T, Families.tensorMap (𝟙 _) a ≫ H = p ∧ Families.tensorMap v (𝟙 L) ≫ H = q

/-- Proposition 12.3. The middle diagram and both natural transformations
belong to the recursive category of Definition 7.1. -/
def item_12_3 : Prop :=
  ∀ {J : Type} [Category.{0} J] {Y : J ⥤ Pure}
    (A : Fin 2 → J ⥤ Base DefinitionSeven.source)
    (p : ∀ j, A j ⋙ RecursiveSource.pureNerve ⟶ Y) (h : PositiveFibrant Y)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (Y.obj x)),
    (∀ j, RecursiveSource.Compares h (p j) (u j)) →
    ∃ M : J ⥤ Base DefinitionSeven.source, ∃ f : ∀ j, M ⟶ A j,
      (∀ j x, ((f j).app x).property.DwyerKan) ∧
      ∃ H : tensorDiagram (M ⋙ RecursiveSource.pureNerve) Δ[1] ⟶ Y,
        ∀ j, insertTime _ j ≫ H = Functor.whiskerRight (f j) RecursiveSource.pureNerve ≫ p j

end Natural
end
end WeakUnits.Paper
