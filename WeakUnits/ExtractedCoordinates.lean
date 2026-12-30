module
public import WeakUnits.ExtractedTriangle

@[expose] public section

/-! # The extracted enrichment has the same components and cell compositions -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test test_iff)
open Labels.Arrays (table liftEntry)
open Shift (includeAt restrictAt view compare comparison)
open Shift.Homs (H multiply compose)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {V : Tower w A.next n} {h : d < w}
    (r : (Tower.step h A V).Recursive) (b : d+1+n ≤ w) {a : B} {x y z : A.X a}
    {t : (theta n).Obj}
theorem encode_times (p : At (H r b x y) t) (q : At (H r b y z) t) :
    encode r b (times (structureAt r b a) p q) =
      (V.system.atShape t).op (high h x y z) (encode r b p) (encode r b q) := by
  have e := Shift.Homs.value r b (p₁ r b x y z) (p₂ r b x y z)
  have k := congrArg (fun f => (Marking.Hom.map f |>.val t).app (m := 0) (join p q)) e
  refine k.trans ?_
  change (V.system.atShape t).op (high h x y z)
    (encode r b (app (first _ _) (join p q))) (encode r b (app (second _ _) (join p q))) = _
  rw [fst,snd]

abbrev originAt (p : (V.system.atShape (theta n).pt).X (bd x y)) :=
  Labels.entry V.marks (a := bd x y) p

theorem image (p : Vertex (H r b x y)) :
    ((compare b (bd x y) r.tail).val (theta n).pt).app (point p) = originAt (encode r b p) :=
  congrArg (fun m : Mor ((H r b x y).val.system.space PUnit.unit)
      (restrict (site n) (V.real (bd x y))) =>
    (Mor.val m (theta n).pt).app (m := 0) p)
    (Realization.natural (includeAt r.tail b (bd x y)))

theorem components (p q : Vertex (H r b x y)) :
    Labels.ClassOf (H r b x y).val.marks .unit p q ↔
    Labels.ClassOf V.marks (bd x y) (encode r b p) (encode r b q) := by
  let Y := (V.real (bd x y)).obj (theta n).pt
  change _ ↔ Y.cls (originAt (encode r b p)) = Y.cls (originAt (encode r b q))
  rw [← image,← image]
  exact ⟨fun e => congrArg ((compare b (bd x y) r.tail).val (theta n).pt).components e,
    fun e => (Shift.comparison r.tail b (bd x y) (theta n).pt).one e⟩

abbrev lifted (p : Vertex (H r b x x)) (t : (theta n).Obj) :=
  liftEntry (A := A) (N := V.system) (h := h) (a := a) (x := x)
    (Tower.step h A V).marks (encode r b p) t

theorem visit_image (p : Vertex (H r b x x)) (t : (theta n).Obj) :
    ((compare b (bd x x) r.tail).val t).app (visit p t) = lifted r b p t :=
  ((compare b (bd x x) r.tail).natural ((theta n).last t) (point p)).trans
    (congrArg ((V.real (bd x x)).act ((theta n).last t)).app (image r b p))

end
end WeakUnits.Cells.Native.Enrichment.Extraction
