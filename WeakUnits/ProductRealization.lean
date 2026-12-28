module
public import WeakUnits.ProductClasses
public import WeakUnits.RecognizedMaps

@[expose] public section

/-! # Projections preserve units and realize the product equivalence -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)
variable {U : Tower w S n} {V : Tower w T n} {Y : B → Pre (theta n)} {Z : C → Pre (theta n)}
    (f : FaceMap R S) (g : FaceMap R T)

theorem original (r : U.Recursive) : Recognition.Recognized U U.label :=
  Recognition.recognize U.complete (Recognition.truncated r) (Recognition.canonical r)

theorem first_marked (r : U.Recursive) (s : V.Recursive) :
    (product f g U V).fst.Marked :=
  Recognition.marked _ (fun a => (U.real (f.map a)).fst (V.real (g.map a))) (fun _ => rfl)
    (recognize f g r s) (original r)

theorem second_marked (r : U.Recursive) (s : V.Recursive) :
    (product f g U V).snd.Marked :=
  Recognition.marked _ (fun a => (U.real (f.map a)).snd (V.real (g.map a))) (fun _ => rfl)
    (recognize f g r s) (original s)

def comparison (r : U.Recursive) (s : V.Recursive) (a : D) :
    Transform ((product f g U V).obj.real a) ((U.real (f.map a)).prod (V.real (g.map a))) :=
  (Strict.Marked.action (first_marked f g r s) a).pair
    (Strict.Marked.action (second_marked f g r s) a)

theorem comparison_square (r : U.Recursive) (s : V.Recursive) (a : D) :
    ((product f g U V).obj.label a).seq (arrow (site n) (comparison f g r s a)) =
      label f g U.label V.label a :=
  congr (congrArg Mor.pair (Strict.Marked.natural (first_marked f g r s) a))
    (Strict.Marked.natural (second_marked f g r s) a)

/-- The equivalence is the pair of the actual realized projections. -/
theorem realization (r : U.Recursive) (s : V.Recursive) (a : D) :
    Realization.Pointwise (comparison f g r s a) := by
  have t := (presents f g r s).1 a
  obtain ⟨m,v⟩ := (Assembly.realized_iff _ _ t.1).mp t
  exact (Realization.pointwise_iff _ t.1 m (comparison_square f g r s a)).mpr v

end
end WeakUnits.Cells.Native.Tower.Tensor
