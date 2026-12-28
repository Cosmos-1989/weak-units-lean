module
public import Geometry.NaturalDiagramPaths

@[expose] public section

/-! # A criterion for one natural span using only the two realized diagrams -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Cells Cells.Native
open Categories (Base weak)
open Ordinary (Relative RelFun SingleRefinement DiagramInverses)
variable {C D : Relative.{1,0}}

variable {F : RelFun C D} {G : RelFun D C} {P : Fin 2 → J ⥤ Base C}

theorem unpack_refinement (s : Ordinary.DiagramSpan (extract (P 0)) (extract (P 1))) :
    WeakSpan P := by
  obtain ⟨M,⟨a⟩,⟨b⟩⟩ := s
  refine ⟨showDiagram M,?_⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact ⟨⟨a.val,fun _ _ f => a.natural f⟩,a.weak⟩
  · have h : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨⟨b.val,fun _ _ f => b.natural f⟩,b.weak⟩

theorem WeakSpan.linked (p : WeakSpan P) : Linked (P 0) (P 1) := by
  obtain ⟨M,t⟩ := p
  exact .trans _ M _ (.symm _ _ (.rel _ _ (t 0))) (.rel _ _ (t 1))

theorem span_iff_linked (h : SingleRefinement C) : WeakSpan P ↔ Linked (P 0) (P 1) :=
  ⟨WeakSpan.linked, fun p => unpack_refinement (h (to_changes p))⟩

theorem span_iff_target (h : SingleRefinement C) (e : DiagramInverses F G) :
    WeakSpan P ↔ Linked (P 0 ⋙ Categories.functor F.toFun) (P 1 ⋙ Categories.functor F.toFun) :=
  ⟨fun s => s.linked.post F,fun z => unpack_refinement ((h.through e).mpr (to_changes z))⟩

theorem chosen_representative (h : SingleRefinement C) (e : DiagramInverses F G)
    (X : J ⥤ Base D) :
    Linked X ((X ⋙ Categories.functor G.toFun) ⋙ Categories.functor F.toFun) ∧
    ∀ A : J ⥤ Base C, Linked X (A ⋙ Categories.functor F.toFun) ↔
      WeakSpan ![A,X ⋙ Categories.functor G.toFun] := by
  obtain ⟨p,u⟩ := h.represent e (extract X)
  refine ⟨from_changes p,fun A => ⟨fun z => unpack_refinement ((u (extract A)).mp (to_changes z)),?_⟩⟩
  intro s
  exact from_changes ((u (extract A)).mpr (h (to_changes s.linked)))

end
end WeakUnits.Geometry.Sites.Diagrams
