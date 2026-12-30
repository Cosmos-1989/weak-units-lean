module
public import WeakUnits.FreeTowerEndpoints

@[expose] public section

/-! # Atomic generators and absence of higher cells follow from freeness -/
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

theorem edges_atomic : AtomicFamily X.generator :=
  atom_image _ (letters₁ X.E).atomic X.match_edges

theorem faces_atomic : AtomicFamily Y.generator :=
  atom_image _ (letters₂ (G X Y)).atomic (match_faces X Y)

theorem solids_atomic : AtomicFamily Z.generator :=
  atom_image _ (letters₃ (H X Y Z)).atomic (match_solids X Y Z)

theorem edge_void₂ (w) (t : X.out.two.X w) : False :=
  nomatch X.pathIso.inv.two.val w t

theorem edge_void₃ (w) (t : X.out.three.X w) : False :=
  nomatch X.pathIso.inv.three.val w t

theorem edge_void₄ (w) (t : X.out.four.X w) : False :=
  nomatch X.pathIso.inv.four.val w t

theorem face_void₃ (w) (t : Y.out.three.X w) : False :=
  nomatch (planeIso X Y).inv.three.val w t

theorem face_void₄ (w) (t : Y.out.four.X w) : False :=
  nomatch (planeIso X Y).inv.four.val w t

theorem solid_void₄ (w) (t : Z.out.four.X w) : False :=
  nomatch (volumeIso X Y Z).inv.four.val w t

def up₁ (R : Pre (siteCat 4)) :
    Domains (nerve₁ X.out) (Presents.lower₁ R) (nerve₄ X.out) R :=
  ((move₁ R (P := X.out) X.edge_void₂).seq (move₂ R X.edge_void₃)).seq (move₃ R X.edge_void₄)

def up₂ (R : Pre (siteCat 4)) :
    Domains (nerve₂ Y.out) (Presents.lower₂ R) (nerve₄ Y.out) R :=
  (move₂ R (P := Y.out) (face_void₃ X Y)).seq (move₃ R (face_void₄ X Y))

def up₃ (R : Pre (siteCat 4)) :
    Domains (nerve₃ Z.out) (Presents.lower₃ R) (nerve₄ Z.out) R :=
  move₃ R (P := Z.out) (solid_void₄ X Y Z)

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
