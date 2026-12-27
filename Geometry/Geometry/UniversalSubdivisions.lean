module
public import Geometry.FreeFibreCategories

@[expose] public section

/-! # Realizing the specific comparison on any free strict presentation -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

namespace Planes
variable (x : X.Arrow₂)

def readIso : IsoCat (All X x)
    (Labelled X.model.nerve₂ (Planar.label (X.read₂ x))) :=
  changeIso X.present₂.iso (s := Planar.label (X.read₂ x)) rfl
    (Computad.PlanarFibre.rigid (X.read₂ x))

theorem shape_read : (readIso X x).functor ⋙ shape _ (Planar.label (X.read₂ x)) =
    shape X.nerve₂ x := rfl

def lemma_4_1 : IsoCat (All X x) (Planar.Target (X.read₂ x)) :=
  (readIso X x).trans (Planar.presentation (X.read₂ x))

theorem base (p : All X x) :
    ((lemma_4_1 X x).functor.obj p).base =
      (Computad.PlanarFibre.erase ((readIso X x).functor.obj p).data).base :=
  Planar.presentation_base _ _

def comparison (h : X.genuine₂ x) : Proper X x ⥤
    Joined (Planar.Left (X.read₂ x)) (Planar.Right (X.read₂ x)) :=
  readProper _ x ⋙ functor (X.collapse₂ x h) ⋙ toJoin _ _

theorem lemma_4_2 (h : X.genuine₂ x) : RealizesEquivalence (comparison X x h) :=
  via_join (J := Planar.Left (X.read₂ x)) (L := Planar.Right (X.read₂ x))
    (puncturedIso (X.rigid₂ x)) (X.collapse₂ x h) (X.join₂ x h)

end Planes

namespace Volumes
variable (x : X.Arrow₃)

def readIso : IsoCat (All X x)
    (Labelled X.model.nerve₃ (Spatial.label (X.read₃ x))) :=
  changeIso X.present₃.iso (s := Spatial.label (X.read₃ x)) rfl
    (Computad.SpatialFibre.rigid (X.read₃ x))

theorem shape_read : (readIso X x).functor ⋙ shape _ (Spatial.label (X.read₃ x)) =
    shape X.nerve₃ x := rfl

def lemma_4_1 : IsoCat (All X x) (Spatial.Target (X.read₃ x)) :=
  (readIso X x).trans (Spatial.presentation (X.read₃ x))

theorem base (p : All X x) :
    ((lemma_4_1 X x).functor.obj p).base =
      (Computad.SpatialFibre.erase ((readIso X x).functor.obj p).data).base :=
  Spatial.presentation_base _ _

def comparison (h : X.genuine₃ x) : Proper X x ⥤
    Joined (Spatial.Left (X.read₃ x)) (Spatial.Right (X.read₃ x)) :=
  readProper _ x ⋙ functor (X.collapse₃ x h) ⋙ toJoin _ _

theorem lemma_4_2 (h : X.genuine₃ x) : RealizesEquivalence (comparison X x h) :=
  via_join (J := Spatial.Left (X.read₃ x)) (L := Spatial.Right (X.read₃ x))
    (puncturedIso (X.rigid₃ x)) (X.collapse₃ x h) (X.join₃ x h)

end Volumes

end Universal

end
end WeakUnits.Geometry.Subdivision
