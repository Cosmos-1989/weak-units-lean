module
public import Geometry.OperatorsInFour

@[expose] public section

/-! # The two subdivision comparisons in the ambient Θ₄ nerve -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

namespace Paths
variable (x : X.Arrow₁)

def includeAll : IsoCat (All X x) (Four.All X (X.ambient₁ x)) :=
  transportAll (X.change₁ x) (X.rigid₁ x)

def includeProper : IsoCat (Proper X x) (Four.Proper X (X.ambient₁ x)) :=
  transportProper (X.change₁ x) (X.rigid₁ x)

theorem principal_globe (h : X.genuine₁ x) :
    (includeAll X x).functor.obj (globe (X.nd₁ x h)) = Four.point X (X.ambient₁ x) := by
  apply congrArg Labelled.mk
  apply (Theta.Fibre.globe_unique _).mp
  apply Classical.byContradiction
  intro u
  exact ((X.change₁ x).restrict (Theta.Fibre.point (X.nd₁ x h))).mpr u
    (Theta.Collapse.topGlobe _).globe

end Paths

namespace Planes
variable (x : X.Arrow₂)

def includeAll : IsoCat (All X x) (Four.All X (X.ambient₂ x)) :=
  transportAll (X.change₂ x) (X.rigid₂ x)

def includeProper : IsoCat (Proper X x) (Four.Proper X (X.ambient₂ x)) :=
  transportProper (X.change₂ x) (X.rigid₂ x)

theorem principal_globe (h : X.genuine₂ x) :
    (includeAll X x).functor.obj (globe (X.nd₂ x h)) = Four.point X (X.ambient₂ x) := by
  apply congrArg Labelled.mk
  apply (Theta.Fibre.globe_unique _).mp
  apply Classical.byContradiction
  intro u
  exact ((X.change₂ x).restrict (Theta.Fibre.point (X.nd₂ x h))).mpr u
    (Theta.Collapse.topGlobe _).globe

def ambientGrothendieck :
    IsoCat (Four.All X (X.ambient₂ x)) (Grothendieck (chains X x)) :=
  (includeAll X x).symm.trans (intrinsic X x)

theorem ambient_projection :
    (ambientGrothendieck X x).functor ⋙ Grothendieck.forget (chains X x) =
      (includeAll X x).inverse ⋙ forgetCuts X x := by
  change ((includeAll X x).inverse ⋙ (intrinsic X x).functor) ⋙ _ = _
  rw [CategoryTheory.Functor.assoc,intrinsic_projection]

def ambientJoin (h : X.genuine₂ x) :
    Four.Proper X (X.ambient₂ x) ⥤ CategoryTheory.Join (Flags X x) (PuncturedBase X x) :=
  (includeProper X x).inverse ⋙ collapseToJoin X x h

theorem ambient_join (h : X.genuine₂ x) : RealizesEquivalence (ambientJoin X x h) :=
  (intrinsic_join X x h).source (includeProper X x).symm

end Planes

namespace Volumes
variable (x : X.Arrow₃)

def includeAll : IsoCat (All X x) (Four.All X (X.ambient₃ x)) :=
  transportAll (X.change₃ x) (X.rigid₃ x)

def includeProper : IsoCat (Proper X x) (Four.Proper X (X.ambient₃ x)) :=
  transportProper (X.change₃ x) (X.rigid₃ x)

theorem principal_globe (h : X.genuine₃ x) :
    (includeAll X x).functor.obj (globe (X.nd₃ x h)) = Four.point X (X.ambient₃ x) := by
  apply congrArg Labelled.mk
  apply (Theta.Fibre.globe_unique _).mp
  apply Classical.byContradiction
  intro u
  exact ((X.change₃ x).restrict (Theta.Fibre.point (X.nd₃ x h))).mpr u
    (Theta.Collapse.topGlobe _).globe

def ambientGrothendieck :
    IsoCat (Four.All X (X.ambient₃ x)) (Grothendieck (chains X x)) :=
  (includeAll X x).symm.trans (intrinsic X x)

theorem ambient_projection :
    (ambientGrothendieck X x).functor ⋙ Grothendieck.forget (chains X x) =
      (includeAll X x).inverse ⋙ forgetCuts X x := by
  change ((includeAll X x).inverse ⋙ (intrinsic X x).functor) ⋙ _ = _
  rw [CategoryTheory.Functor.assoc,intrinsic_projection]

def ambientJoin (h : X.genuine₃ x) :
    Four.Proper X (X.ambient₃ x) ⥤ CategoryTheory.Join (Flags X x) (PuncturedBase X x) :=
  (includeProper X x).inverse ⋙ collapseToJoin X x h

theorem ambient_join (h : X.genuine₃ x) : RealizesEquivalence (ambientJoin X x h) :=
  (intrinsic_join X x h).source (includeProper X x).symm

end Volumes

end Universal

end
end WeakUnits.Geometry.Subdivision
