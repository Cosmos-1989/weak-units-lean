module
public import Geometry.FlagDiagrams
public import Geometry.UniversalSubdivisions

@[expose] public section

/-! # The Grothendieck construction over the full subcategory of actual base presentations -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

open Theta (Fibre)

namespace Planes
variable (x : X.Arrow₂)

abbrev Base := Bases X.nerve₂ x
abbrev PuncturedBase := ProperBases X.nerve₂ x

abbrev forgetCuts : All X x ⥤ Base X x :=
  flatten (X.rigid₂ x) (X.projection₂ x)

def collapseAdjunction : forgetBase _ x ⊣ forgetCuts X x :=
  adjunction (X.rigid₂ x) (X.projection₂ x)

abbrev identifyBase : IsoCat (Base X x) (Obj (X.Base₂ x)) :=
  index (X.rigid₂ x) (X.projection₂ x)

abbrev flags :=
  flagFamily (Planar.Slots (X.read₂ x)) (Planar.precedence (X.read₂ x))

abbrev chains : Base X x ⥤ Cat.{0,0} := (identifyBase X x).functor ⋙ flags X x

def useFlags : IsoCat (All X x) (Grothendieck (flags X x)) :=
  (lemma_4_1 X x).trans (flagIso _ _ (Planar.listing (X.read₂ x)))

/-- Lemma 4.1 with the actual full subcategory as the base. -/
def intrinsic : IsoCat (All X x) (Grothendieck (chains X x)) :=
  reindex (flags X x) (identifyBase X x) (useFlags X x)

theorem intrinsic_projection :
    (intrinsic X x).functor ⋙ Grothendieck.forget (chains X x) = forgetCuts X x := by
  apply over_actual
  exact functor_ext fun p => ((X.projection₂ x).retract
    ((X.projection₂ x).project.app p.data)).symm

def identifyProper (h : X.genuine₂ x) :
    IsoCat (PuncturedBase X x) (Obj (X.Base₂ x).rest) :=
  (properBaseIso (X.rigid₂ x)).trans (iso (X.properBases₂ x h))

abbrev Flags := Obj (Planar.Left (X.read₂ x))

def collapseToJoin (h : X.genuine₂ x) :
    Proper X x ⥤ CategoryTheory.Join (Flags X x) (PuncturedBase X x) :=
  comparison X x h ⋙
    (joinOfIso (IsoCat.refl (Flags X x)) (identifyProper X x h).symm).functor

/-- Lemma 4.2 with the punctured full subcategory on the right. -/
theorem intrinsic_join (h : X.genuine₂ x) : RealizesEquivalence (collapseToJoin X x h) :=
  (lemma_4_2 X x h).target
    (joinOfIso (IsoCat.refl (Flags X x)) (identifyProper X x h).symm)

end Planes

namespace Volumes
variable (x : X.Arrow₃)

abbrev Base := Bases X.nerve₃ x
abbrev PuncturedBase := ProperBases X.nerve₃ x

abbrev forgetCuts : All X x ⥤ Base X x :=
  flatten (X.rigid₃ x) (X.projection₃ x)

def collapseAdjunction : forgetBase _ x ⊣ forgetCuts X x :=
  adjunction (X.rigid₃ x) (X.projection₃ x)

abbrev identifyBase : IsoCat (Base X x) (Obj (X.Base₃ x)) :=
  index (X.rigid₃ x) (X.projection₃ x)

abbrev flags :=
  flagFamily (Spatial.Slots (X.read₃ x)) (Spatial.precedence (X.read₃ x))

abbrev chains : Base X x ⥤ Cat.{0,0} := (identifyBase X x).functor ⋙ flags X x

def useFlags : IsoCat (All X x) (Grothendieck (flags X x)) :=
  (lemma_4_1 X x).trans (flagIso _ _ (Spatial.listing (X.read₃ x)))

/-- Lemma 4.1 with the actual full subcategory as the base. -/
def intrinsic : IsoCat (All X x) (Grothendieck (chains X x)) :=
  reindex (flags X x) (identifyBase X x) (useFlags X x)

theorem intrinsic_projection :
    (intrinsic X x).functor ⋙ Grothendieck.forget (chains X x) = forgetCuts X x := by
  apply over_actual
  exact functor_ext fun p => ((X.projection₃ x).retract
    ((X.projection₃ x).project.app p.data)).symm

def identifyProper (h : X.genuine₃ x) :
    IsoCat (PuncturedBase X x) (Obj (X.Base₃ x).rest) :=
  (properBaseIso (X.rigid₃ x)).trans (iso (X.properBases₃ x h))

abbrev Flags := Obj (Spatial.Left (X.read₃ x))

def collapseToJoin (h : X.genuine₃ x) :
    Proper X x ⥤ CategoryTheory.Join (Flags X x) (PuncturedBase X x) :=
  comparison X x h ⋙
    (joinOfIso (IsoCat.refl (Flags X x)) (identifyProper X x h).symm).functor

/-- Lemma 4.2 with the punctured full subcategory on the right. -/
theorem intrinsic_join (h : X.genuine₃ x) : RealizesEquivalence (collapseToJoin X x h) :=
  (lemma_4_2 X x h).target
    (joinOfIso (IsoCat.refl (Flags X x)) (identifyProper X x h).symm)

end Volumes

end Universal

end
end WeakUnits.Geometry.Subdivision
