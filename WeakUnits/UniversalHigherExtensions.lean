module
public import WeakUnits.UniversalEdgeExtension

@[expose] public section

/-! # Fixed-boundary comparisons for arbitrary free adjoining steps in dimensions two and three -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out) (Z : Adjoin at₃ Y.out)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} {C : Fin 2 → Four.{0}}
    (b : ∀ j, AtThree.FullLabels (C j) R)

variable (k : InjectiveFibrant R)

include k in
theorem planes (a : ∀ j, StrictMap Y.out (C j))
    (h : (letters₂ (G X Y)).Comparison (ends₂ b (precompose (planeIso X Y) a))) :
    Families (Y.base (faces_atomic X Y)) (up₂ X Y R) (Extension.endpoints b a) := by
  refine via_model (letters₂ (G X Y)) ((planeIso X Y).nerve at₂.hi) _ _
    (core_image _ (letters₂ (G X Y)).atomic (match_faces X Y)) k h ?_
  intro j
  refine composite_end at₂.hi (planeIso X Y) (D := Presents.lower₂ R) (fun i => lab₂ (b i)) a
    (up₂ X Y R) j _ ?_
  unfold up₂
  erw [Domains.total_seq]
  exact (congrArg (move₃ R (P := Y.out) (face_void₄ X Y)).total.to.app
      (track₂ (b j) (a j) (face_void₃ X Y))).trans
    (track₃ (b j) (a j) (face_void₄ X Y))

include k in
theorem volumes (a : ∀ j, StrictMap Z.out (C j))
    (h : (letters₃ (H X Y Z)).Comparison (ends₃ b (precompose (volumeIso X Y Z) a))) :
    Families (Z.base (solids_atomic X Y Z)) (up₃ X Y Z R) (Extension.endpoints b a) := by
  refine via_model (letters₃ (H X Y Z)) ((volumeIso X Y Z).nerve at₃.hi) _ _
    (core_image _ (letters₃ (H X Y Z)).atomic (match_solids X Y Z)) k h ?_
  intro j
  exact composite_end at₃.hi (volumeIso X Y Z) (D := Presents.lower₃ R) (fun i => lab₃ (b i))
    a (up₃ X Y Z R) j _ (track₃ (b j) (a j) (solid_void₄ X Y Z))

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
