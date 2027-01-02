module
public import Geometry.StrictNerveTheorem
public import WeakUnits.PortClassification
public import WeakUnits.ComputadTruncations
public import Geometry.CliqueSubstitution
public import Geometry.StrictDiscretePlane
public import Geometry.PrincipalArrowSubdivisions
public import Geometry.StrictComputadSubdivisionTheorem
public import Geometry.ProperFaceTheorem
public import Geometry.AmbientCollapseTheorem
public import WeakUnits.DeletionUniqueness
public import Geometry.StrictGeneratorTransport
public import WeakUnits.NaturalAttachmentTheorem
public import Geometry.FunctorialBoundaryTheorem

@[expose] public section

/-! # The pasting theorem and its subsidiary results through the fixed-boundary construction

All the comparisons are stated for specified shapes, arrows, maps or labels. The three
families of attachments use the actual source and target cells, including equal faces.
-/
namespace WeakUnits.Paper
open CategoryTheory
open Theta Theta.Site StrictTower
open Geometry
noncomputable section

section Pasting
open Geometry.Unital Geometry.Unital.Boundaries Geometry.Sites
open StrictTower.Computad StrictTower.Computad.Boundaries Rewriting.Computad
open StrictTower.Globes
open StrictTower.Globes.Internal (Plane)

/-- The pushout comparison for one family of disks with its two specified faces. -/
def diskComparison {z w : (theta 4).Obj} {I : Type} {X Y : Three.Obj}
    (S : test.Shell w) (B : test.Ball w) (d : GlobeFaces (Support.thetaSystem 4) z w)
    (a : I → Bool → Cell z X) (l : Three.Hom X Y) (t : I → Cell w Y) : Prop :=
  (∃! m, assigns (X := ⟨X⟩) S d a m) ∧
  ∀ m : I → (rim S ⟶ (⟨X⟩ : StrictCat 3)), assigns S d a m →
    ∃ k : ∀ i, inc first_tests S B ≫ (t i : globe test w ⟶ (⟨Y⟩ : StrictCat 3)) = m i ≫ l,
      Mono (edges first_tests S B I) ∧
      Mono (comparison (Y := ⟨Y⟩) first_tests S B (m := m) (l := l) (t := t) k) ∧
      SegalSpace.equivalences (Support.thetaSystem 4)
        (comparison (Y := ⟨Y⟩) first_tests S B (m := m) (l := l) (t := t) k)

/-- Theorem 1.3. No injectivity or distinctness of the two faces is required. -/
def item_1_3 : Prop :=
  ∀ (P : Plane) (J : Type) (c : J → Bool → (cells 3 2).obj P.H),
    (∀ i e, Globes.side 3 1 e P.H (c i false) = Globes.side 3 1 e P.H (c i true)) →
    (∀ i e, P.Wires (c i e)) →
    (∀ i e, (P.path (P.b i e)).total.word ≠ []) ∧
    (∃ T, ∃ k : Three.Hom P.H T, ∃ u : J → (cells 3 3).obj T,
      Generated (n := 3) 2 k u c) ∧
    ∀ T (k : Three.Hom P.H T) (u : J → (cells 3 3).obj T),
      Generated (n := 3) 2 k u c →
      TruncationTest.Identifies ((test.map P.l).seq ((test.map P.m).seq (test.map k))) 0 ∧
      TruncationTest.Identifies ((test.map P.m).seq (test.map k)) 1 ∧
      TruncationTest.Identifies (test.map k) 2 ∧
      diskComparison shell₁ ball₁ faces₁ (X := P.D) (Y := P.L)
        (fun i e => (globular 3 0).name (P.v (P.a i e))) P.l
        (fun i => (globular 3 1).name (P.t i)) ∧
      diskComparison shell₂ ball₂ faces₂ (X := P.L) (Y := P.H)
        (fun i e => (globular 3 1).name (P.b i e)) P.m
        (fun i => (globular 3 2).name (P.s i)) ∧
      diskComparison shell₃ ball₃ faces₃ (X := P.H) (Y := T)
        (fun i e => (globular 3 2).name (c i e)) k (fun i => (globular 3 3).name (u i))

end Pasting

section Planar
open Rewriting Rewriting.Connections Rewriting.PortContexts Rewriting.NamedRegions

/-- Lemma 2.1. Equality of strict arrows and both directions of the port reading. -/
def item_2_1 : Prop :=
  (∀ (P : Globes.Internal.Plane) (a : (Globes.cells 3 2).obj P.H),
    ∃ p h, P.lower.realize₂ (x := (P.lower.planar a).src) (y := (P.lower.planar a).dst) p h = a) ∧
  (∀ (P : Globes.Internal.Plane) (x y : P.lower.C.graph.Obj)
      (p q : Rewriting.Path P.lower.syntax₂)
      (u : P.lower.C.graph.Walk x p.src y) (v : P.lower.C.graph.Walk x q.src y),
    P.lower.realize₂ p u = P.lower.realize₂ q v ↔ p.src = q.src ∧ Exchange p.steps q.steps) ∧
  (∀ (P : Rules) (v : Rewriting.Path P), ∃ D : Board P, D.path = v) ∧
  ∀ (P : Rules) (D : Board P),
    (∀ a, ¬ Relation.TransGen (Feeds D.order D.steps) a a) ∧
    (∀ w : Rewriting.Path P, D.state = Cell.ofPath w ↔
      D.path.src = w.src ∧ Exchange D.steps w.steps) ∧
    (∀ l, Exchange D.steps l ↔ ∃! q, Connections.Reading D q l) ∧
    (∀ q, (D.order.Perm q ∧ Orders.Extends (Relation.TransGen (Feeds D.order D.steps)) q) ↔
      ∃! l, Connections.Reading D q l) ∧
    ∀ σ : D.Event → D.Event,
      (∀ a i j, Follow D.order D.steps i (some a) j →
        Follow D.order D.steps i (some (σ a)) j) →
      (∀ a b i j, Leads D.order D.steps a i (some b) j →
        Leads D.order D.steps (σ a) i (some (σ b)) j) → σ = id

/-- Lemma 2.2. Contract the individual port connections, omitting internal edges. -/
def item_2_2 : Prop :=
  ∀ (P : Rules) (G : Incidence P.Edge) (x y : G.Obj) (D : Board P)
    (A : Signature P.Edge) (F : Fill A P.sig) (S : A.Box → D.Event → Prop),
    G.Legal P.sig → G.Walk x D.path.src y → F.Complete →
    (∀ i, Nonempty (Rewriting.Occurrence D (F.insert i) (S i))) →
    (Subsingleton A.Box → ∃! s : Based G x y A, Realizes S F s.raw) ∧
    ((∃ s : Based G x y A, Realizes S F s.raw) ↔
      NamedRegions.Disjoint S ∧ ∀ i, ¬ Relation.TransGen (Contracted S) i i) ∧
    ∀ s t : Based G x y A, Realizes S F s.raw → Realizes S F t.raw → s = t

/-- Lemma 2.3. The test also applies to an empty family or a single hole. -/
def item_2_3 : Prop :=
  ∀ (P : Rules) (G : Incidence P.Edge) (x y : G.Obj) (D : Board P)
    (A : Signature P.Edge) (F : Fill A P.sig) (S : A.Box → D.Event → Prop),
    G.Legal P.sig → G.Walk x D.path.src y → F.Complete →
    (∀ i, Nonempty (Rewriting.Occurrence D (F.insert i) (S i))) →
    ((∀ i j, i ≠ j → SideBySide G x y F S i j) ↔
      ∃! s : Based G x y A, Realizes S F s.raw)

end Planar

section Events
open Rewriting
open Geometry.Subdivision.StrictHistories

/-- Lemma 3.1. The signs are arbitrary at the common vertex. -/
def item_3_1 : Prop :=
  ∀ P : Globes.Internal.Computad,
    (∀ a : (Globes.cells 3 3).obj P.T, ∃ p h,
      P.realize₃ (x := (P.spatial a).src) (y := (P.spatial a).dst) p h = a) ∧
    (∀ (x y : P.C.graph.Obj) (p q : Path3 P.syntax₃)
        (u : P.C.graph.Walk x p.src.src y) (v : P.C.graph.Walk x q.src.src y),
      P.realize₃ p u = P.realize₃ q v ↔ p.src = q.src ∧ Exchange3 p.steps q.steps) ∧
    (∀ a b : Action P.syntax₃, Compatible a true b false ↔
      ∃ c d, Swap a b c d ∧ ∀ c' d', Swap a b c' d' → c' = c ∧ d' = d) ∧
    ∀ (x y : P.C.graph.Obj) (s : Fin 3 → Bool) (u : Fin 3 → Action P.syntax₃) (r : P.C.Two x y),
      (∀ i, (u i).atSide (s i) = r.val) →
      (∀ i j, i ≠ j → Compatible (u i) (s i) (u j) (s j)) →
      ∃ D : Cube P.syntax₃ (Fin 3), D.vertex s = r.val ∧ (∀ i, D.edge s i = u i) ∧
        (∀ T : Cube P.syntax₃ (Fin 3), T.vertex s = r.val → (∀ i, T.edge s i = u i) → T = D) ∧
        (∀ t, P.C.graph.Walk x (D.vertex t).src y) ∧
        ∀ i j (h : i ≠ j) (S : Square P.syntax₃), S.row (s j) = u i → S.col (s i) = u j →
          D.face s (duo i j) (duo_inj h) = S

open Geometry.Occurrence Words Orders Factorizations
open Rewriting.Computad.Occurrences

/-- Theorem 3.2. The same finite poset governs histories, adjacent moves and cuts. -/
def item_3_2 : Prop :=
  ∀ (P : Globes.Internal.Computad) (a : Globes.TopCells 3 P.T),
    Finite (Occ P a) ∧
    (IsEmpty (Occ P a) ↔ Globes.Identity P.T a) ∧
    (∃ f : Extensions P a ≃ {l // P.Runs₃ a l},
      ∀ (t : Extensions P a) (p q : List (E (P.top a))) (i j : Occ P a),
        word t.val = p ++ i.name :: j.name :: q →
        (∀ u : Extensions P a, Adjacent Rewriting.Swap (p.length + 1) (f t).val (f u).val ↔
          word u.val = p ++ j.name :: i.name :: q) ∧
        ((∃! u : Extensions P a, Adjacent Rewriting.Swap (p.length + 1) (f t).val (f u).val) ↔
          ¬ i ≤ j ∧ ¬ j ≤ i)) ∧
    ((description 3).HasDimension (P.volume a) 3 →
      ∃ g : {l // Globes.StringOf P.T l a} ≃ ChainsAt (P.top a),
        (∀ s, (g s).flag.val = [] ↔ s.val = [a]) ∧
        ∀ s t, (g s).flag.val.Sublist (g t).flag.val ↔
          Finer (Rewriting.model3 P.syntax₃) (P.top a).val
            (s.val.map fun x => (P.top x).val) (t.val.map fun x => (P.top x).val))

open Rewriting.Marked
open Rewriting.Marked.Register (indexAt)

/-- Lemma 3.3. The two injections agree with the names obtained in a single substitution. -/
def item_3_3 : Prop :=
  ∀ (P : Globes.Internal.Computad) (d : Axis) (a b c : Globes.TopCells 3 P.T)
    (h : P.Product d a b c),
    (Globes.Internal.Old 3 P.k a → IsEmpty (Occ P a)) ∧
    (Globes.Internal.Old 3 P.k b → IsEmpty (Occ P b)) ∧
    (∃ e : (Occ P a ⊕ Occ P b) ≃o Occ P c,
      (∀ i, (e (.inl i)).name = P.occurrenceMap h (.inl i.name)) ∧
      (∀ i, (e (.inr i)).name = P.occurrenceMap h (.inr i.name))) ∧
    ∀ (X Y : Assembly P.syntax₃) (l : X.arrow = (P.top a).val) (r : Y.arrow = (P.top b).val)
      (v : Assembly.Fits d X Y), ∃ w : (Assembly.join d X Y v).arrow = (P.top c).val,
      indexAt (Assembly.join d X Y v) (P.top c).val w =
        P.occurrenceMap h ∘ Sum.map (indexAt X _ l) (indexAt Y _ r)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting.Computad

/-- Lemma 3.4. The positive free extension has both the stationary and moving letters. -/
def item_3_4 : Prop :=
  ∀ P : Globes.Internal.Computad,
    FreeExtension faces₁ P.C.first.inc P.C.first.generator
      (fun i e => if e then P.C.graph.dst i else P.C.graph.src i) ∧
    FreeExtension (L := P.C.one) faces₂ P.C.barPlane.second.inc P.C.barPlane.letter₂
      P.C.barPlane.box_end ∧
    (∀ x, Unordered P (Globes.topIdentity 2 P.T x)) ∧
    (∀ (d : Axis) (a b c : Globes.TopCells 3 P.T), P.Product d a b c →
      (Unordered P c ↔ Unordered P a ∧ Unordered P b)) ∧
    ∃ F : P.C.barPlane.Globe₂ ≃ {a : Globes.TopCells 3 P.T // ∀ i j : Occ P a, i ≤ j → i = j},
      (∀ i : P.I, (F (P.C.barPlane.letter₂ (.inr i))).val =
        Globes.topIdentity 2 P.T ((Globes.cells 3 2).map P.k (P.s i))) ∧
      (∀ z : P.J, (F (P.C.barPlane.letter₂ (.inl z))).val = P.u z) ∧
      (∀ p, (P.spatial (F p).val).src = p.src ∧ (P.spatial (F p).val).dst = p.dst) ∧
      (∀ p q, Globes.pathSide P.T true (F p).val = Globes.pathSide P.T false (F q).val ↔
        p.src = q.src ∧ p.principal.val.dst = q.principal.val.src) ∧
      (∀ p q r, Globes.axis₀ 2 P.T (F p).val (F q).val (F r).val ↔
        Triangle (C := theta 1) P.C.barPlane.nerve₂ inner₁ p q r) ∧
      (∀ p q r, Globes.axis₁ 1 P.T (F p).val (F q).val (F r).val ↔
        Triangle (C := base) (homs (C := theta 1) P.C.barPlane.nerve₂) () p q r)

end Events

section Subdivisions
open Geometry.Subdivision Geometry.Subdivision.StrictComputad
open Geometry.Subdivision.StrictComputad.Principal

/-- Lemma 4.1. Each stratum is exhausted by the indicated parameters.
The transition functor restricts chains of ideals to each finer slot. -/
def item_4_1 : Prop :=
  ∀ P : Globes.Internal.Computad,
    (∀ r : P.Arrow, (description 3).HasDimension r 2 →
      ∃! x : Planar P, P.planeArrow x.val = r) ∧
    (∀ r : P.Arrow, (description 3).HasDimension r 3 →
      ∃! x : Spatial P, P.volume x.val = r) ∧
    (∀ x : (Globes.cells 3 2).obj P.H,
      ∃ e : IsoCat (All P (P.planeArrow x)) (Grothendieck (SlotCuts.Plane.eventDiagram P x)),
        e.functor ⋙ Grothendieck.forget _ = PlaneCuts.forgetCuts P x ∧
        ∀ (p q : All P (P.planeArrow x))
          (d : (e.functor.obj p).base ⟶ (e.functor.obj q).base),
          (∃! f : p ⟶ q, (e.functor.map f).base = d) ↔
            SlotCuts.Keeps (SlotCuts.Plane.regions P x) (SlotCuts.Plane.index P x)
              (p := e.functor.obj p) (q := e.functor.obj q) d) ∧
    ∀ x : (Globes.cells 3 3).obj P.T,
      ∃ e : IsoCat (All P (P.volume x)) (Grothendieck (SlotCuts.Space.eventDiagram P x)),
        e.functor ⋙ Grothendieck.forget _ = VolumeCuts.forgetCuts P x ∧
        ∀ (p q : All P (P.volume x))
          (d : (e.functor.obj p).base ⟶ (e.functor.obj q).base),
          (∃! f : p ⟶ q, (e.functor.map f).base = d) ↔
            SlotCuts.Keeps (SlotCuts.Space.regions P x) (SlotCuts.Space.index P x)
              (p := e.functor.obj p) (q := e.functor.obj q) d

/-- Lemma 4.2. The homotopy equivalence is induced by the comparison functor.
The two empty-factor conventions hold on the simplicial join itself. -/
def item_4_2 : Prop :=
  (∀ P : Globes.Internal.Computad,
    (∀ (a : (Globes.cells 3 2).obj P.H) (h : ¬ Globes.Internal.Old 2 P.m a),
      ∃ e : ContinuousMap.HomotopyEquiv (classifying (Proper P (P.planeArrow a)))
        (classifying (CategoryTheory.Join (CutOrder.BoxCuts P a) (PlaneCuts.PuncturedBase P a))),
        e.toFun = (SSet.toTop.map (CategoryTheory.nerveMap (CutOrder.planar P a h))).hom) ∧
    ∀ (a : (Globes.cells 3 3).obj P.T) (h : ¬ Globes.Internal.Old 3 P.k a),
      ∃ e : ContinuousMap.HomotopyEquiv (classifying (Proper P (P.volume a)))
        (classifying (CategoryTheory.Join (CutOrder.EventCuts P a) (VolumeCuts.PuncturedBase P a))),
        e.toFun = (SSet.toTop.map (CategoryTheory.nerveMap (CutOrder.spatial P a h))).hom) ∧
  ∀ A B : CutMaps.Thin,
    Nonempty (joinSpace A B ≃ₜ classifying (CategoryTheory.Join (Obj A) (Obj B))) ∧
    ((A.Obj → False) → Nonempty (joinSpace A B ≃ₜ realization B)) ∧
    ((B.Obj → False) → Nonempty (joinSpace A B ≃ₜ realization A))

/-- Proposition 4.3. The puncture deletes exactly the initial globe. -/
def item_4_3 : Prop :=
  ∀ (P : Globes.Internal.Computad) (r : P.Arrow),
    Nonempty (Limits.IsInitial (globe P r)) ∧
    (∀ p : All P r, StrictChart.proper (description 3) (A := P.T) r p ↔ p ≠ globe P r) ∧
    (¬ (description 3).HasDimension r 0 → ¬ P.Generator r →
      ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve (Proper P r))))

end Subdivisions

section Attachments
open Geometry.Sites Geometry.Sites.ProperFaces
open Theta.Collapse Theta.Dimension

/-- Lemma 5.1. The proper-support inclusion on the full site, in particular on Θ₄. -/
def item_5_1 : Prop :=
  ∀ (n : ℕ) (t : (theta n).Obj), ¬ (Support.thetaSystem n).globe t →
    Mono (arrowOf ((Support.thetaSystem n).proper t)) ∧
    SegalSpace.equivalences (Support.thetaSystem n) (arrowOf ((Support.thetaSystem n).proper t))

/-- Lemma 5.2. The unique collapse and the induced collapse on every first leg. -/
def item_5_2 : Prop :=
  ∀ (P : Globes.Internal.Computad) (x : (theta 4).Obj) (a : P.partitions.T.obj x),
    ∃ p : Decomposition P.partitions.T a,
      Split p.map ∧ (∃ k, Quotients.Sequence P.partitions.T a p.map p.label k) ∧
      OnGenerators P.partitions.T p.label ∧
      OnArrows P.partitions.T p.label ∧ P.partitions.T.res p.map p.label = a ∧
      total (X := P.partitions.T) p.label = total (X := P.partitions.T) (x := x) a ∧
      Nonempty (Limits.IsInitial p) ∧
      (∀ q : Decomposition P.partitions.T a, Split q.map → q = p) ∧
      ∀ q : Decomposition P.partitions.T a,
        (∃ t : Decomposition (yo q.shape) (x := x) q.map, Split t.map) ∧
        ∀ t : Decomposition (yo q.shape) (x := x) q.map, Split t.map →
          p.shape = t.shape ∧ HEq p.map t.map ∧ HEq p.label (P.partitions.T.res t.label q.label)

open Geometry.Subdivision.StrictComputad Geometry.Subdivision.Generators
open Geometry.Sites.PresentationColimits.Weighted.Change
open StrictTower.Computad (Three)
open Theta.GlobularTest Rewriting.Computad Rewriting.Unmarked
open StrictTower.Globes.Internal.Computad (Substitutions realizeMap)

/-- Remark 5.3. Transport all presentations over the domain diagrams, and choose
extensions simultaneously on the three skeleta for arbitrary relative parameters. -/
def item_5_3 : Prop :=
  (∀ (P Q : Globes.Internal.Computad) (F : Three.Hom P.T Q.T),
    (∀ i, ∃ j, (Globes.cells 3 1).map F (P.named₁ i) = Q.named₁ j) →
    (∀ i, ∃ j, (Globes.cells 3 2).map F (P.named₂ i) = Q.named₂ j) →
    (∀ i, ∃ j, (Globes.cells 3 3).map F (P.named₃ i) = Q.named₃ j) →
    (description 3).LiftsDecompositions F ∧
    (∀ r : P.Arrow, ∃ U : IsoCat (All P r) (All Q (Three.mul r F)),
      ∃ V : IsoCat (Proper P r) (Proper Q (Three.mul r F)),
        U.functor ⋙ domains Q (Three.mul r F) = domains P r ∧
        V.functor ⋙ domainsProper Q (Three.mul r F) = domainsProper P r ∧
        V.functor ⋙ inclusion Q (Three.mul r F) = inclusion P r ⋙ U.functor ∧
        ∀ p : All P r, HEq (U.functor.obj p).label (Three.mul p.label F)) ∧
    ∃ s : Substitutions P Q, (realizeMap (P := P) (Q := Q) s).val = F ∧
      Pairs (s := P.C.pathStep) (t := Q.C.pathStep)
        P.C.graph.unaryWeights Q.C.graph.unaryWeights s.path ∧
      Pairs (s := P.C.planeStep) (t := Q.C.planeStep) P.C.binaryWeights Q.C.binaryWeights s.panel ∧
      Pairs (s := P.C.spaceStep) (t := Q.C.spaceStep) P.C.ternaryWeights Q.C.ternaryWeights s.volume) ∧
  ∀ T, Local (Support.thetaSystem 4) T →
    ∀ (Y : WeakUnits.Pasting.Simp) (U V : WeakUnits.Pasting.Sub Y) (j : WeakUnits.Pasting.Below U V),
      Nonempty (Cellular.Relative shapes₁ (test T j)) ∧
      Nonempty (Cellular.Relative shapes₂ (test T j)) ∧
      Nonempty (Cellular.Relative shapes₃ (test T j)) ∧
      ∀ (a : Cellular.Relative shapes₁ (test T j))
        (b : Cellular.Relative shapes₂ (test T j)) (c : Cellular.Relative shapes₃ (test T j)),
      let E := GlobularTest.rules a b c
      ∀ (P Q : FreeComputad HorizontalScreen.row faces₁ faces₂ faces₃) (F : NatMap P.T Q.T),
        TakesNames P Q F → (E P).third.Natural (E Q).third F ∧
          ∃ p q, Compatible P Q F p q ∧ (E P).first.Natural (E Q).first p ∧
            (E P).second.Natural (E Q).second q

end Attachments

section FixedBoundary
open Geometry.Sites Geometry.Sites.Skeleton
open StrictTower.Globes.Boundary
open SSet Opposite
open scoped Simplicial

/-- Lemma 6.1. Segality is unconditional on the top fibres. The second part
identifies both legs of a single natural span, including its action on parallel pairs. -/
def item_6_1 : Prop :=
  (∀ (B : (strict 3).Obj) (X : Full (theta 4))
      (u : simplicial (N (n := 3) B).const ⟶ res (Reduction.top 3).i ⋙ X),
    SegalSpace.Local (Support.thetaSystem 4) X →
    IsPullback (labelling u).ambient (labelling u).boundary
      (unit (Reduction.top 3).i X) ((ran (Reduction.top 3).i).map u) ∧
    SegalSpace.Local (Support.thetaSystem 4) (fixedBoundary u) ∧
    (Sites.Truncated X →
      (∀ x, Small.ZeroType ((fixedBoundary u).obj x)) ∧
      ∃ A : (strict 4).Obj, ∃ s : Low B A,
        ∃ q : fixedBoundary u ⟶ simplicial (N (n := 4) A).const,
          pointwise _ q ∧
          (∃ i : simplicial (N (n := 3) B).const ≅ res (Reduction.top 3).i ⋙ fixedBoundary u,
            i.hom ≫ (res (Reduction.top 3).i).whiskerLeft (labelling u).ambient = u ∧
            i.hom ≫ (res (Reduction.top 3).i).whiskerLeft q = transform s.to.const) ∧
          ∀ p : Ends B, ∃ e : π₀ (complex u p.pair : SSet) ≃ Between s p,
            ∃ m : (complex u p.pair : SSet) ⟶ (fixedBoundary u).obj (Prescribed.globe 3),
              m ≫ (labelling u).ambient.app (Prescribed.globe 3) = (complex u p.pair).ι ∧
              ∀ t, (Globes.globular 4 4).read ((q.app (Prescribed.globe 3)).app (op ⦋0⦌)
                (m.app (op ⦋0⦌) t)) = (e (π₀.mk t)).val)) ∧
  (∀ P : Enriched.Diagram.Input, pointwise _ (Enriched.Diagram.left.app P) ∧
    ∀ p : Ends P.obj.left.val,
      Nonempty (π₀ (complex (Enriched.Diagram.label P) p.pair : SSet) ≃
        Between (Enriched.Diagram.boundary P) p)) ∧
  Enriched.Diagram.base.hom ≫ Enriched.Diagram.left₃ = Enriched.Diagram.lowerIso.hom ∧
  Enriched.Diagram.base.hom ≫ Enriched.Diagram.right₃ = Enriched.Diagram.inputs ∧
  ∀ (P Q : Enriched.Diagram.Index) (w : P ⟶ Q) (c : π₀ (Enriched.Diagram.fibres.obj P)),
    (Enriched.Diagram.cells Q (mapπ₀ (Enriched.Diagram.fibres.map w) c)).val =
      (Globes.cells 4 4).map (Enriched.Diagram.categories.map w.val)
        (Enriched.Diagram.cells P c).val

end FixedBoundary

end
end WeakUnits.Paper
