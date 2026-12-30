module
public import WeakUnits.EnrichmentRecognition
public import WeakUnits.WalkingModel

@[expose] public section

/-! # Selecting a prescribed vertex of a hom model by a strict functor -/
namespace WeakUnits.Cells.Native.Enrichment.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open J (walking)
open Pasting (HEquiv)
open Pasting.Translation (Test IsPoint product_test test_iff)
open Globular.Products (onArrows projections)
variable {X Y : Model n} {t : (theta n).Obj}
def Hits (f : Arrow (walking n) X) (p : Vertex X) :=
  ∀ u : Vertex (walking n), app f u = p

theorem exists_selector (h : n ≤ 3) (p : Vertex X) :
    ∃ f : Arrow (walking n) X, Hits f p := by
  obtain ⟨f,k⟩ := J.lemma_14_1_model h X (Tower.Coord.read X.val p)
  refine ⟨f,fun u => ?_⟩
  let v := Tower.Coord.read (walking n).val u
  have d : app f (Tower.Coord.name (walking n).val v) =
      Tower.Coord.name X.val ((Tower.Coord.head f.read).val .unit v) :=
    Tower.Coord.natural f.read v
  rw [k,Tower.Coord.name_read] at d
  exact d.trans (Tower.Coord.name_read (U := X.val) p)

def baseVertex (n : Nat) : Vertex (walking n) :=
  Classical.choice ((J.resolution 0 n (J.fits n)).resolved.inhabited ())

theorem pointlike (n : Nat) (t : (theta n).Obj) :
    IsPoint (((walking n).val.real .unit).obj t) :=
  (J.resolution 0 n (J.fits n)).resolved.point () t

theorem on_point (f : Arrow X Y) (p : Vertex X) :
    (f.send.val (theta n).pt).app (point p) = point (app f p) :=
  congrArg (fun m : Mor (X.val.system.space PUnit.unit)
    (restrict (site n) (Y.val.real PUnit.unit)) =>
      (m.val (theta n).pt).app (m := 0) p) (Realization.natural (Decoding.marked f))

theorem on_visit {f : Arrow (walking n) X} {p : Vertex X} (h : Hits f p) (t : (theta n).Obj) :
    (f.send.val t).app (visit (baseVertex n) t) = visit p t := by
  refine (f.send.natural ((theta n).last t) (point (baseVertex n))).trans ?_
  rw [on_point,h (baseVertex n)]
  rfl

end
end WeakUnits.Cells.Native.Enrichment.Selection
