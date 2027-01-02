module
public import Geometry.UniversalNaturalTheorem
public import Geometry.StrictComparisonPrism
public import Geometry.LocalizedFamilyTests
public import WeakUnits.DefinitionSevenIsomorphism
public import WeakUnits.SpanOfPureLabels

@[expose] public section

/-! # Relative paths and strict comparison on the recursive source

Use the pure nerve directly on the objects and arrows of Definition 7.1.
Both comparisons are prescribed. The middle diagram lives in the same
category and its two maps give a natural homotopy over the original target.
-/
namespace WeakUnits.Geometry.Sites.Diagrams.RecursiveSource
open CategoryTheory
open scoped Simplicial
open Categories (Base weak)
open Cells Cells.Native
open Cells.DefinitionSeven (toCellular fromCellular)
open Families (tensorDiagram insertTime)
noncomputable section

def pureNerve : Base DefinitionSeven.source ⥤ Pure where
  obj A := Prescribed.plain A.val.val
  map {A B} f := Prescribed.action (Levels.on₄
    (show StrictMap A.val.val B.val.val from f.val))
  map_id A := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro i
    apply ConcreteCategory.hom_ext
    intro s
    exact Levels.ident₄ (A := A.val.val) (x := some t.unop) s
  map_comp f g := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro i
    apply ConcreteCategory.hom_ext
    intro s
    exact Levels.seq₄ f.val g.val (x := some t.unop) s

variable {J : Type} [Category.{0} J] {Y : J ⥤ Pure}
    {D : J ⥤ Base DefinitionSeven.source}

abbrev cells (D : J ⥤ Base DefinitionSeven.source) : J ⥤ Base Algebraic.source :=
  D ⋙ Categories.functor toCellular.toFun

theorem nerve_eq (D : J ⥤ Base DefinitionSeven.source) :
    Diagrams.pureNerve (cells D) = D ⋙ pureNerve := rfl

/-- The rectangular tests are imposed on the actual components of p. -/
def Compares (h : PositiveFibrant Y) (p : D ⋙ pureNerve ⟶ Y)
    (u : ∀ x, ObjectPresentation (Y.obj x)) : Prop :=
  ∀ x, Theta.Indexed.PureRows.Comparison ((u x).toPresentation h)
    (Prescribed.label (P := (D.obj x).val.val) (Z := Y.obj x) (p.app x))

theorem compares_iff (h : PositiveFibrant Y) (p : D ⋙ pureNerve ⟶ Y)
    (u : ∀ x, ObjectPresentation (Y.obj x)) :
    Compares h p u ↔ Diagrams.Compares (A := cells D) h p u := by
  apply forall_congr'
  intro x
  exact iff_of_eq (congrArg (Theta.Indexed.PureRows.Comparison ((u x).toPresentation h))
    (Families.Universal.mark_eq (A := cells D) p x).symm)

/-- Naturality detects weak transitions before passage to the localization. -/
theorem detects {E : J ⥤ Base DefinitionSeven.source} (q : D ⟶ E)
    (k : ∀ x, weak DefinitionSeven.source (q.app x)) {x y : J} (g : x ⟶ y) :
    weak DefinitionSeven.source (D.map g) ↔ weak DefinitionSeven.source (E.map g) := by
  have eq := congrArg (fun f : D.obj x ⟶ E.obj y => weak DefinitionSeven.source f) (q.naturality g)
  constructor
  · intro l
    have b := eq.mp (DefinitionSeven.laws.compose l (k y))
    exact (E.map g).property.weak.mpr
      (Theta.Indexed.weak_cancel_left (D.obj x).val.property (E.obj x).val.property
        (E.obj y).val.property (E.map g).property.unital
        ((q.app x).property.weak.mp (k x))
        ((DefinitionSeven.seq (q.app x) (E.map g)).property.weak.mp b))
  intro l
  exact DefinitionSeven.laws.cancel (k y) (eq.mpr (DefinitionSeven.laws.compose (k x) l))

variable (A : Fin 2 → J ⥤ Base DefinitionSeven.source) (p : ∀ j, A j ⋙ pureNerve ⟶ Y)
    (h : PositiveFibrant Y) (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (Y.obj x))
    (c : ∀ j, Compares h (p j) (u j))

/-- The free sources and both endpoint maps in the relative extension problem. -/
abbrev OnFree : Prop :=
  Families.Universal.OnFree (T := Y) (paired (fun j => cells (A j)) p)

include h u c in
private theorem common (j) : Diagrams.Compares (A := cells (A j)) h (p j) (u 0) :=
  (Diagrams.compares_iff (A := cells (A j)) h (p j) (u 0)).mpr
    ((Diagrams.compares_iff (A := cells (A j)) h (p j) (u j)).mp
      ((compares_iff h (p j) (u j)).mp (c j)))

include h u c in
theorem lemma_12_1 : OnFree A p :=
  Families.Universal.lemma_12_1 (fun j => cells (A j)) p h (u 0) (common A p h u c)

/-- A strict span in the recursive category together with a comparison path
whose ends are the given maps precomposed with its two legs. -/
def Span : Prop :=
  ∃ M : J ⥤ Base DefinitionSeven.source, ∃ f : ∀ j, M ⟶ A j,
    (∀ j x, ((f j).app x).property.DwyerKan) ∧
    (∀ j, ∀ {x y : J} (g : x ⟶ y),
      (M.map g).property.DwyerKan ↔ ((A j).map g).property.DwyerKan) ∧
    ∃ H : tensorDiagram (M ⋙ pureNerve) Δ[1] ⟶ Y,
      ∀ j, insertTime _ j ≫ H = Functor.whiskerRight (f j) pureNerve ≫ p j

include h u c in
theorem proposition_12_3 : Span A p := by
  obtain ⟨M,f,r,H,s⟩ := comparison_prism (fun j => cells (A j)) p h (u 0) (common A p h u c)
  let N := M ⋙ Categories.functor fromCellular.toFun
  let q : ∀ j, N ⟶ A j := fun j => Functor.whiskerRight (f j) (Categories.functor fromCellular.toFun)
  have k (j x) : weak DefinitionSeven.source ((q j).app x) := fromCellular.weak _ (r j x)
  refine ⟨N,q,k,?_,H,s⟩
  intro j x y g
  exact detects (q j) (k j) g

include h u c in
theorem comparison : OnFree A p ∧ Span A p :=
  ⟨lemma_12_1 A p h u c,proposition_12_3 A p h u c⟩

end
end WeakUnits.Geometry.Sites.Diagrams.RecursiveSource
