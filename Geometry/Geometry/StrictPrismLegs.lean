module
public import WeakUnits.LabelledStrictSpan
public import Geometry.StrictDiagramSpan
public import Geometry.DiagramEndpointTimes

@[expose] public section

/-! # The pure nerve on strict natural transformations and prescribed endpoint maps -/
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

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}
open Theta.Indexed.View (height₄)
open Families (insertTime tensorDiagram along endpoint homotopy)
variable {D E G : J ⥤ Base Algebraic.source}

def strictProjection (f : D ⟶ E) :
    Theta.Indexed.Projection (recDiagram (sourceData D)).strict (recDiagram (sourceData E)).strict :=
  ⟨fun a => (f.app a).val,fun i => congrArg Subtype.val (f.naturality i)⟩

def pureArrow (f : D ⟶ E) : pureNerve D ⟶ pureNerve E :=
  along (height₄.proj (strictProjection f))

theorem pureArrow_id (D : J ⥤ Base Algebraic.source) : pureArrow (𝟙 D) = 𝟙 (pureNerve D) := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro i
  apply ConcreteCategory.hom_ext
  intro s
  exact Levels.ident₄ (A := (D.obj a).val.val) (x := some t.unop) s

theorem pureArrow_comp (f : D ⟶ E) (g : E ⟶ G) :
    pureArrow (f ≫ g) = pureArrow f ≫ pureArrow g := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro i
  apply ConcreteCategory.hom_ext
  intro s
  exact Levels.seq₄ (f.app a).val (g.app a).val (x := some t.unop) s

def pureFunctor (J : Type) [Category.{0} J] :
    (J ⥤ Base Algebraic.source) ⥤ J ⥤ Pure where
  obj := pureNerve
  map := pureArrow
  map_id := pureArrow_id
  map_comp := pureArrow_comp

theorem endpoint_pure (f : D ⟶ E) (p : pureNerve E ⟶ Y) :
    endpoint (T := Y) (no_auxiliary_value D)
      ((naturalLabels E Y p).pull (strictProjection f)).label = pureArrow f ≫ p := by
  let q := fun _ : Fin 2 => (naturalLabels E Y p).label
  have h := Families.along_end (T := Y) (no_auxiliary_value D) (no_auxiliary_value E)
    (height₄.proj (strictProjection f)) q 0
  have e : endpoint (T := Y) (no_auxiliary_value E) (q 0) = p :=
    (pureLabels _ (no_auxiliary_value E) Y).symm_apply_apply p
  rw [e] at h
  exact h.symm

end
end WeakUnits.Geometry.Sites.Diagrams
