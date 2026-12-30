module
public import WeakUnits.RebasedScenes
public import WeakUnits.RestorePaths

@[expose] public section

/-! # Lemma 11.1 for a free extension given by its universal property -/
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
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
open Pasting.Arc (atEnd Joins)
open Domains (onPart)

abbrev generating₂ (R : Pre (siteCat 4)) := (up₂ X Y R).part (Y.base (faces_atomic X Y))
abbrev previous₂ (R : Pre (siteCat 4)) := (up₂ X Y R).part (Term.skeletonOf (nerve₂ Y.out))

theorem old₂ (R : Pre (siteCat 4)) : Below (previous₂ X Y R) (generating₂ X Y R) :=
  (up₂ X Y R).mono (Y.globes (faces_atomic X Y)).old

theorem lemma_11_1 (p : AtThree.FullLabels P R) (q : AtThree.FullLabels Q R)
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (l : PureRows.Comparison u p) (r : PureRows.Comparison u q)
    (a : StrictMap Y.out P) (b : StrictMap Y.out Q)
    (t : Y.NewValues a) (s : Y.NewValues b) (m : Y.EquivalentValues a t) :
    Restores (previous₂ X Y R) (generating₂ X Y R)
      ((on₄ a).seq p).label ((on₄ b).seq q).label
      ((on₄ (Y.replaceFaces a t)).seq p).label ((on₄ (Y.replaceFaces b s)).seq q).label := by
  unfold previous₂ generating₂
  rw [← lower₂,← core₂,← read_scene X Y p a,← read_scene X Y q b,
    ← read_altered X Y p a t,← read_altered X Y q b s]
  apply Restores.push _ (letters₂ (G X Y)).letterGlobes.old _ (inherit₂ X Y R)
  intro _ D i g h e f same w
  exact (readInput X Y p a).lemma_11_1_of_equivalence (readInput X Y q b)
    u k z ((PureRows.section_nine k z u).mp l) ((PureRows.section_nine k z u).mp r)
    (readValues X Y a t) (readValues X Y b s) (read_equivalence X Y a t m) i e f same w

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
