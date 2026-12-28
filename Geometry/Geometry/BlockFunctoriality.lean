module
public import Geometry.SurvivingBlocks

@[expose] public section

/-! # Functoriality of block origins and of the resulting top ordinal maps -/

namespace WeakUnits.Geometry.Subdivision.Universal.Volumes
open CategoryTheory Labelled Rewriting Rewriting.FreeTower FreeTower.VolumeLabels
open Rewriting.Marked Rewriting.Marked.Register Occurrence
open Theta Collapse WeakUnits.Interval WeakUnits.Interval.Stack Strict3 Cube
noncomputable section

variable {X : FreeTower} {x : X.Arrow₃} {p q r : All X x}

variable {e : (plan p).Refines (plan q)} {d : Roads p q e} (w : Restricts p q e d)
    (i : Place (plan p).shape) (j : Place (plan q).shape) (h : Visits e.map i j)

variable {f : (plan q).Refines (plan r)} {g : (plan p).Refines (plan r)}
    {a : Roads q r f} {b : Roads p r g} (u : Restricts q r f a) (v : Restricts p r g b)
    (k : Place (plan r).shape) (l : Visits f.map j k) (m : Visits g.map i k)

theorem origin_comp (t : Blocks r k) :
    origin d w i j h (origin a u j k l t) = origin b v i k m t := by
  obtain ⟨z,rfl⟩ := ranks_onto r k t
  rw [origin_at,origin_at,origin_at]
  exact congrArg (ranks p i) (DFunLike.congr_fun (within_trans e f g i j k h l m) z)

include w u v in
theorem cut_comp (s : ℕ) (hs : s ≤ ((readCell p.data).columns i).n) :
    (a j k l).atV ((d i j h).atV s hs) ((d i j h).bound s hs) =
      (b i k m).atV s hs := by
  have bounds := (a j k l).bound _ ((d i j h).bound s hs)
  have boundt := (b i k m).bound s hs
  have hlt (t : Blocks r k) :
      t.val < (a j k l).atV ((d i j h).atV s hs) ((d i j h).bound s hs) ↔
      t.val < (b i k m).atV s hs := by
    refine (origin_cut u j k l t _ ((d i j h).bound s hs)).symm.trans
      ((origin_cut w i j h _ s hs).symm.trans ?_)
    rw [origin_comp w i j h u v k l m]
    exact origin_cut v i k m t s hs
  rcases lt_trichotomy ((a j k l).atV ((d i j h).atV s hs) ((d i j h).bound s hs))
      ((b i k m).atV s hs) with t|t|t
  · exact False.elim ((lt_irrefl _) ((hlt ⟨_,lt_of_lt_of_le t boundt⟩).mpr t))
  · exact t
  · exact False.elim ((lt_irrefl _) ((hlt ⟨_,lt_of_lt_of_le t bounds⟩).mp t))

end
end WeakUnits.Geometry.Subdivision.Universal.Volumes
