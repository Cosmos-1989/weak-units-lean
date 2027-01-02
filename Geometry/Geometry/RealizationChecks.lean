module
public import Geometry.RealizationClaims
public import Geometry.CylinderAsFunctor
public import WeakUnits.GlobularRepresentation

@[expose] public section

/-! # Proofs of the representation and realization statements -/

namespace WeakUnits.Paper
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Tower.Tensor (functorial_iff)
open Globular (Model Arrow)

section Representation
open Geometry.Sites.Skeleton.Selection (components graph)
open Rewriting.Construction (Representative)

theorem check_1_1 : item_1_1 := by
  intro X c t
  let V := Representative.build c.fibrant t
  let A := Globular.selected c t
  let P := Globular.recursive A
  obtain ⟨j,w⟩ := Globular.selected_comparison c t
  obtain ⟨f,h,_,_⟩ := P.along c j w
  obtain ⟨g,k,l,r⟩ := Rect.Direct.inverse P.complete.fibrant.injective
    c.fibrant.injective (p := f) h
  exact ⟨V,V.model.one.laws,V.model.two.laws,V.model.three.laws,V.model.four.laws,
    ⟨components V,fun u x y z => graph V u x y z⟩,
    (functorial_iff _).mpr A.property,A.property,f,g,h,k,
    Theta.Direct.Interval.of_related P.complete.fibrant.injective l,
    Theta.Direct.Interval.of_related c.fibrant.injective r⟩
end Representation

section Definition
open Globular.Ground
open Tower.Tensor (definition_7_1 morphism dk_step)

theorem check_7_1 : item_7_1 := by
  refine ⟨retract,section_eq,?_,?_,?_⟩
  · intro A B
    exact ⟨⟨faithful,full⟩,fun f => ⟨weak f,detects f⟩⟩
  · intro w d n h B S A U
    refine ⟨(functorial_iff _).symm.trans definition_7_1,?_,?_⟩
    · intro a D x p
      exact ⟨fun e => ⟨e.idem,e.left,e.right⟩,fun e => ⟨e.1,e.2.1,e.2.2⟩⟩
    intro C T A' V f p q r s
    refine ⟨(morphism r s _).symm,fun e => (dk_step r s e).trans ?_⟩
    have m := Tower.Strict.inner ((morphism r s _).mp e)
    exact and_congr Iff.rfl ⟨fun z => ⟨m,z⟩,fun ⟨_,z⟩ => z⟩
  · intro A B f
    refine ⟨f.property.essentiallySurjective,f.property.weak.symm.trans ?_⟩
    exact and_congr Iff.rfl ⟨fun z => ⟨FourNerve.keeps₁ f.property.unital,z⟩,fun ⟨_,z⟩ => z⟩
end Definition

section KanExtensions
open CategoryTheory
open Geometry Geometry.Sites
open Geometry.Sites.SiteKan.Quasi
open scoped WeakUnits.Geometry.Sites.PureAmbient

theorem check_7_2 : item_7_2 := by
  intro n
  obtain ⟨a,b⟩ := Geometry.lemma_7_2_intrinsic n
  obtain ⟨c,d⟩ := SiteKan.Quasi.lemma_7_2 n
  exact ⟨⟨ran_derived _,c.whole _,fun F s => (a F s).realized⟩,
    ⟨ran_derived _,d.whole _,fun F s => (b F s).realized⟩⟩

theorem check_7_3 : item_7_3 := by
  intro n
  have := Sites.Extension.preserves (Forms.thetaForms n)
  refine ⟨fun F => inferInstance,?_,lan_derived _,Sites.Extension.compare _⟩
  intro F G u h
  infer_instance
end KanExtensions

section Realization
open CategoryTheory
open Geometry.Sites Geometry.Sites.MarkedCompletion
open Geometry.Sites.MarkedCompletion.GlobularCylinder
open Geometry.Sites.MarkedCompletion.Bivariant

theorem check_7_4 : item_7_4 := by
  intro n
  refine ⟨commutes n,fun u => ⟨(toPositive n).naturality u,
    (toPure n).naturality u,(toRectangles n).naturality u⟩,?_⟩
  intro A
  let P := Globular.recursive A
  refine ⟨GlobularCylinder.target A,Recursive.weak P,Recursive.agrees P,?_,?_,?_⟩
  · rw [marked_one,send_id]
  · intro T k
    have h := MarkedCompletion.compare (weakUnits A) k
    exact ⟨h.positive,h.pureSite,h.rectangle,h.pure,h.grid,h.sites⟩
  intro B f
  refine ⟨natural_label (marked f),criterion f,Recursive.square P (Globular.recursive B) f,?_⟩
  intro C g
  rw [marked_mul,send_comp]
end Realization

section Recognition
open Cells.Native.Recognition.Rectangular

theorem check_8_1 : item_8_1 := by
  intro n S X k t u
  have tests := Geometry.RecognitionTest.criteria S (read (single u))
  refine tests.trans ?_
  constructor
  · intro c
    obtain ⟨r,f,e,w,_,g,v,l,b⟩ := (Successive.lemma_8_1 k t u).mp c
    exact ⟨(functorial_iff S).mp r,r,f,g,e,w,v,l,b⟩
  · rintro ⟨r,s,f,g,e,w,_,_,_⟩
    exact (Successive.detects (P := Globular.recursive (⟨S,r⟩ : Model n))
      (u := u) (f := f) k t e).mpr ⟨s,w⟩
end Recognition

theorem check_14_1 : item_14_1 := by
  intro m b H e
  obtain ⟨f,h⟩ := J.lemma_14_1_model b H e
  exact ⟨f,(Tower.Tensor.morphism ((functorial_iff _).mpr (J.walking m).property)
    ((functorial_iff _).mpr H.property) f.read).mpr f.marked,h⟩

theorem check_14_2 : item_14_2 := by
  intro m b O H D x e
  obtain ⟨a,c⟩ := Enrichment.Selection.proposition_14_2 D b e
  exact ⟨Enrichment.Selection.exists_selector b e,a,c,
    fun _ _ h => (Enrichment.SuccessiveActions.weak_iff h D e).symm⟩

end WeakUnits.Paper
