module
public import Geometry.PastingClaims

@[expose] public section

/-! # Proofs of the pasting and fixed-boundary claims -/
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

private theorem disk_test {z w : (theta 4).Obj} {I : Type} {X Y : Three.Obj}
    {S : test.Shell w} {B : test.Ball w} {d : GlobeFaces (Support.thetaSystem 4) z w}
    {a : I → Bool → Cell z X} {l : Three.Hom X Y} {t : I → Cell w Y}
    (h : Assembles S B d a l t) : diskComparison S B d a l t := by
  refine ⟨h.1, ?_⟩
  intro m hm
  obtain ⟨k, f⟩ := h.2 m hm
  exact ⟨k, f.inclusion, f.monic, f.segal⟩

theorem check_1_3 : item_1_3 := by
  intro P J c parallel wires
  obtain ⟨existsFree, allFree⟩ := Geometry.Unital.Boundaries.theorem_1_3 P c ⟨parallel,wires⟩
  refine ⟨P.nonempty, existsFree, ?_⟩
  intro T k u free
  obtain ⟨one, two, three⟩ := allFree k u free
  obtain ⟨v,e,f⟩ := (P.extend c ⟨parallel,wires⟩ free).truncations
  exact ⟨v,e,f,disk_test one, disk_test two, disk_test three⟩

end Pasting

section Planar
open Rewriting Rewriting.Connections Rewriting.PortContexts Rewriting.NamedRegions

theorem check_2_1 : item_2_1 := by
  refine ⟨fun P => P.lower.represented₂, fun P _ _ p q u v => P.lower.lemma_2_1 p q u v, ?_⟩
  constructor
  · intro P v
    obtain ⟨D, eq, _⟩ := Connections.lemma_2_1 v
    exact ⟨D,eq⟩
  · intro P D
    have c := Connections.classify D
    exact ⟨c.order.1, c.equality, c.histories, c.extensions, c.rigidity⟩

theorem check_2_2 : item_2_2 := by
  intro P G x y D A F S legal walk full occurs
  have uniq (s t : Based G x y A) (u : Realizes S F s.raw) (v : Realizes S F t.raw) :
      s = t := Based.ext (Realizes.unique full u v)
  refine ⟨?_, ?_, uniq⟩
  · intro one
    exact (solves_iff legal walk).mpr (NamedRegions.single full (fun i => Classical.choice (occurs i)))
  · rw [contracted_eq]
    constructor
    · rintro ⟨s,h⟩
      exact ((based_2_2 legal walk full).mp ⟨s,h,fun t ht => uniq t s ht h⟩).2
    · intro h
      obtain ⟨s,u,_⟩ := (based_2_2 legal walk full).mpr ⟨occurs,h⟩
      exact ⟨s,u⟩

theorem check_2_3 : item_2_3 := by
  intro P G x y D A F S legal walk full occurs
  exact based_2_3 legal walk full (S := S) (fun i => Classical.choice (occurs i))

end Planar

section Events
open Rewriting
open Geometry.Subdivision.StrictHistories

theorem check_3_1 : item_3_1 := by
  intro P
  refine ⟨P.represented₃, fun _ _ p q u v => P.lemma_3_1 p q u v, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨c,d,u⟩ := swappable.mpr h
      exact ⟨c,d,u, fun _ _ v => v.unique u⟩
    · rintro ⟨_,_,h,_⟩
      exact h.middle
  · intro x y
    exact (P.C.lemma_3_1 x y).2.2.2 (Fin 3)

open Geometry.Occurrence Words Orders Factorizations
open Rewriting.Computad.Occurrences

theorem check_3_2 : item_3_2 := by
  intro P a
  refine ⟨inferInstance, no_events P a,
    ⟨Geometry.Subdivision.StrictHistories.histories P a, ?_⟩, ?_⟩
  · intro t p q i j e
    exact ⟨fun u => Geometry.Occurrence.exchange_iff (r := t) (s := u) (i := i) (j := j) e,
      exchange P a e⟩
  intro degree
  have h := (full_iff P a).mp degree
  exact ⟨idealChains P a h, empty_chain P a h, refinement_iff P a h⟩

open Rewriting.Marked
open Rewriting.Marked.Register (indexAt)

theorem check_3_3 : item_3_3 := by
  intro P d a b c h
  refine ⟨(idle P a).mpr, (idle P b).mpr, ⟨lemma_3_3 P h, left P h, right P h⟩, ?_⟩
  intro X Y l r v
  exact ⟨_, P.product_coherence h l r v⟩

theorem check_3_4 : item_3_4 := by
  intro P
  have free := lemma_3_4 P
  exact ⟨free.1, free.2.1, unordered_id P, fun _ a _ _ h => unordered_product P a h,
    letters P, old_generator P, new_generator P, exterior P, paths P, across P, along P⟩

end Events

section Subdivisions
open Geometry.Subdivision Geometry.Subdivision.StrictComputad
open Geometry.Subdivision.StrictComputad.Principal

theorem check_4_1 : item_4_1 := by
  intro P
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r h
    obtain ⟨x,eq⟩ := (planes P).surjective ⟨r,h⟩
    have e : P.planeArrow x.val = r := congrArg Subtype.val eq
    exact ⟨x,e,fun y hy => Subtype.ext (plane_injective P (hy.trans e.symm))⟩
  · intro r h
    obtain ⟨x,eq⟩ := (volumes P).surjective ⟨r,h⟩
    have e : P.volume x.val = r := congrArg Subtype.val eq
    exact ⟨x,e,fun y hy => Subtype.ext (volume_injective P (hy.trans e.symm))⟩
  · intro x
    exact ⟨SlotCuts.Plane.by_events P x, SlotCuts.Plane.by_events_projection P x,
      fun p q => SlotCuts.Plane.unique_lift P x (p := p) (q := q)⟩
  · intro x
    exact ⟨SlotCuts.Space.by_events P x, SlotCuts.Space.by_events_projection P x,
      fun p q => SlotCuts.Space.unique_lift P x (p := p) (q := q)⟩

theorem check_4_2 : item_4_2 :=
  ⟨fun P => ⟨CutOrder.planar_join P, CutOrder.spatial_join P⟩,
    fun A B => ⟨⟨joinHomeo A B⟩, fun e => ⟨emptyLeft e⟩, fun e => ⟨emptyRight e⟩⟩⟩

theorem check_4_3 : item_4_3 :=
  fun P r => ⟨⟨initial P r⟩, deleted P r, StrictComputad.proposition_4_3 P r⟩

end Subdivisions

section Attachments
open Geometry.Sites Geometry.Sites.ProperFaces
open Theta.Collapse Theta.Dimension

theorem check_5_1 : item_5_1 := by
  intro n t h
  have u := (ProperFaces.lemma_5_1 h).2.2.2.1
  exact ⟨u.mono,u.segalTest⟩

theorem check_5_2 : item_5_2 := by
  intro P x a
  obtain ⟨p,h⟩ := Decomposition.exists_split (X := P.partitions.T) a
  have k : Effective P.partitions.T := P.partitions.effective₃_four
  have g : OnGenerators P.partitions.T p.label := (k.check _).mpr p.nd
  refine ⟨p,h,⟨_, Quotients.realize k h g p.comp⟩,g,(k.composites _).mp g,p.comp,?_,
    ⟨Geometry.Subdivision.ReducedTests.initial (Decomposition.initial k h)⟩,
    fun q w => Decomposition.rigid w h, ?_⟩
  · exact (total_active p.label (active_of_split _ h)).symm.trans
      (congrArg (total (X := P.partitions.T) (x := x)) p.comp)
  · intro q
    exact ⟨Decomposition.exists_split (X := yo q.shape) q.map,Decomposition.through k h q⟩

open Geometry.Subdivision.StrictComputad Geometry.Subdivision.Generators
open Geometry.Sites.PresentationColimits.Weighted.Change
open StrictTower.Computad (Three)
open Theta.GlobularTest Rewriting.Computad Rewriting.Unmarked

theorem check_5_3 : item_5_3 := by
  constructor
  · intro P Q F f g h
    obtain ⟨lift, charts, s, e, pairs, _⟩ := generator_transport (P := P) (Q := Q) F f g h
    exact ⟨lift, charts, s, e, pairs.paths, pairs.plane, pairs.volume⟩
  · intro T localTarget Y U V j
    have k := GlobularTest.local_iff.mp localTarget
    refine ⟨⟨Cellular.Shapes.relative (P := shapes₁) tested₁ k j⟩,
      ⟨Cellular.Shapes.relative (P := shapes₂) tested₂ k j⟩,
      ⟨Cellular.Shapes.relative (P := shapes₃) tested₃ k j⟩, ?_⟩
    intro a b c E P Q F names
    obtain ⟨three, p, q, compatible, one, two, _⟩ := GlobularTest.natural_rules a b c names
    exact ⟨three,p,q,compatible,one,two⟩

end Attachments

section FixedBoundary
open Geometry.Sites Geometry.Sites.Skeleton
open StrictTower.Globes.Boundary
open SSet Opposite
open scoped Simplicial

theorem check_6_1 : item_6_1 := by
  have d := Enriched.Diagram.lemma_6_1
  refine ⟨?_, ?_, d.2.1, d.2.2.1, fun _ _ w c => (Enriched.Diagram.on_classes w c).symm⟩
  · intro B X u localX
    obtain ⟨H,h⟩ := Enriched.lemma_6_1 u localX
    refine ⟨Skeleton.Label.square (labelling u),H.segal,?_⟩
    intro trunc
    obtain ⟨A,s,q,r⟩ := h trunc
    exact ⟨(H.truncated trunc).zero,A,s,q,r.weak,r.lower,r.cells⟩
  · intro P
    have result := (d.1 P).2
    exact ⟨result.weak,fun p => ⟨(result.cells p).choose⟩⟩

end FixedBoundary

end
end WeakUnits.Paper
