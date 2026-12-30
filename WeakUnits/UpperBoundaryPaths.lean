module
public import WeakUnits.AllShapeTruncation
public import WeakUnits.GeneratingGlobes
public import WeakUnits.PurePathExtension
public import WeakUnits.RepresentableSolutionDescent
public import WeakUnits.StagePaths

@[expose] public section

/-! # A path on the lower skeleton and a matching path on each top cell -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}

variable {a b c : (siteCat n).Obj} {Y : Pre (siteCat n)}
open Pasting (Truncated)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic)
open Attachment
open Term (skeletonOf on_skeleton)
namespace Upper
variable {P : SetPre (siteCat n)} (e : Fin 2 → (space (full P) Y).obj 0)
   (v : (space (skeletonOf P) Y).obj 1)

theorem seen (r : c ≠ (siteCat n).pt) (s : P.obj c)
    (f : (siteCat n).hom a c) (l : low n a) :
    (skeletonOf P).has (P.res f s) := (on_skeleton _).mpr ⟨source_real f r,l⟩

theorem cut_eq (r : c ≠ (siteCat n).pt) (s : P.obj c) :
    cut (skeletonOf P) s = (bound n).sk c := by
  apply Part.ext
  intro a f
  exact (on_skeleton _).trans ((and_iff_right (source_real f r)).trans (skeleton f r).symm)

def Faces : Prop :=
  ∀ t : P.obj (peak n), ∃ w : (Y.obj (peak n)).obj 1,
    (∀ j, atEnd w j = Interval.ends e t j) ∧
    ∀ {a} (f : (siteCat n).hom a (peak n)) (l : low n a),
      (Y.act f).app w = v.val _ (seen (peak_real _) t f l)

def rim (r : c ≠ (siteCat n).pt) (s : P.obj c) :
    Label ((bound n).sk c) (Y.level 1) where
  val f h := v.val _ (seen r s f ((skeleton f r).mp h))
  natural f g h := (v.congr _ ((skeletonOf P).stable f (seen r s g
    ((skeleton g r).mp h))) (P.comp f g s).symm).trans (v.natural f _ _)

theorem matched (d : Faces e v) (r : c ≠ (siteCat n).pt) (s : P.obj c)
    (i : (siteCat n).hom (peak n) c) :
    Matched (Y := Y) (Interval.ends e s) (rim v r s) i := by
  obtain ⟨w,h,k⟩ := d (P.res i s)
  exact ⟨w,fun j => (h j).trans ((e j).natural i s trivial),
    fun f l => (k f l).trans (v.congr _ (seen r s _ l) (P.comp f i s))⟩

end Upper
end
end WeakUnits.Theta.Positive.PureSite
