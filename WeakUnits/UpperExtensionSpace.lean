module
public import WeakUnits.UpperBoundaryPaths

@[expose] public section

/-! # Extending paths by testing only the top cells, with no freeness hypothesis -/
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

variable (d : ∀ j, (select Y (top (skeletonOf P))).app (e j) = atEnd v j)
include d

theorem entry (h : Target 0 Y) (u : Faces e v) (r : c ≠ (siteCat n).pt) (s : P.obj c) :
    Nonempty ((Interval.problem e v d).atSection s |>.obj 0) := by
  have sides (i : Port c) := matched e v u r s i.val
  let p : InputPaths (Y := Y) (Interval.ends e s) (rim v r s) :=
    ⟨fun i => Classical.choose (sides i),fun i => (Classical.choose_spec (sides i)).1,
      fun i => (Classical.choose_spec (sides i)).2,fun f l j =>
        (Label.at_eq (d j) _ (seen r s f l)).symm.trans ((e j).natural f s trivial)⟩
  obtain ⟨q,g,k,_⟩ := p.lift r h.fibrant
  rw [Interval.local_path]
  exact Interval.from_edge g (Label.ext fun f m =>
    k f ((on_skeleton _).mp m).2)

theorem acyclic (h : Target 0 Y) (u : Faces e v) (p : P.obj (siteCat n).pt → False) :
    Acyclic (Indexed.Extensions (select Y (top (skeletonOf P))) e v) := by
  rw [← Interval.solutions e v d]
  apply Problem.descent h.fibrant.injective
  intro c s _
  have r : c ≠ (siteCat n).pt := by
    rintro rfl
    exact p s
  have b := entry e v d h u r s
  rw [Interval.local_path] at b ⊢
  have z : ∀ t, Truncated (fibre (evaluate Y (cut (skeletonOf P) s)) t).toSimp := by
    rw [cut_eq r s]
    exact h.zero_on_shapes r
  intro L W
  exact Pasting.Fillers.zero_paths (evaluate_fib h.fibrant.injective _)
    _ _ (Interval.sides e v d s) (z _) b W

end Upper
end
end WeakUnits.Theta.Positive.PureSite
