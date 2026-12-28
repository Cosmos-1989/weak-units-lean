module
public import Geometry.IndexedPresheaves
public import WeakUnits.CellwiseSpan

@[expose] public section

/-! # Ordinary functor diagrams and strict natural transformations with weak components -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Categories (Base)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}}

def sourceData (A : J ⥤ Base C) : Ordinary.Fun (Categories.read J) C.toCategory where
  obj x := (A.obj x).val
  map f := A.map f
  one x := A.map_id x
  mul f g := A.map_comp f g

def sourceFunctor (A : Ordinary.Fun (Categories.read J) C.toCategory) : J ⥤ Base C where
  obj x := ⟨A.obj x⟩
  map f := A.map f
  map_id x := A.one x
  map_comp f g := A.mul f g

def WeakSpan (A : Fin 2 → J ⥤ Base C) : Prop :=
  ∃ M : J ⥤ Base C, ∀ j, ∃ t : M ⟶ A j, ∀ x, Categories.weak C (t.app x)

theorem span_of_changes (A : Fin 2 → J ⥤ Base C)
    (M : Ordinary.Fun (Categories.read J) C.toCategory)
    (h : ∀ j, Nonempty (Theta.Indexed.WeakChange (C := C) M (sourceData (A j)))) :
    WeakSpan A := by
  refine ⟨sourceFunctor (C := C) M,?_⟩
  intro j
  obtain ⟨p⟩ := h j
  exact ⟨⟨p.val,fun _ _ f => p.natural f⟩,p.weak⟩

theorem WeakSpan.post {A : Fin 2 → J ⥤ Base C} (w : WeakSpan A) (F : RelFun C D) :
    WeakSpan (fun j => A j ⋙ Categories.functor F.toFun) := by
  obtain ⟨M,h⟩ := w
  refine ⟨M ⋙ Categories.functor F.toFun,?_⟩
  intro j
  obtain ⟨t,k⟩ := h j
  exact ⟨Functor.whiskerRight t _,fun x => F.weak _ (k x)⟩

end
end WeakUnits.Geometry.Sites.Diagrams
