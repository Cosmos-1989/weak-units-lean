module
public import WeakUnits.TopCellTests

@[expose] public section

/-! # Natural comparison over a fixed lower path from tests at individual top cells -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Positive Positive.PureSite
open PureSite.Term (on_skeleton skeletonOf)
open Pasting (Simp Map)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
noncomputable section
variable {J : Category.{0,0}} {n : Nat} {a b : J.Obj}
    {X : SetPre (siteCat n)} {Y : Pre (siteCat n)}
    {M : Source J (siteCat n)} {T : Target J (siteCat n)}
namespace UpperPaths

variable (e : Fin 2 → (maps M T).obj 0) (v : (maps (skeleton M).source T).obj 1)
abbrev extendSpace := Extensions (project (skeleton M).inclusion T) e v

theorem necessary {z : (maps M T).obj 1} (s : ∀ j, atEnd z j = e j)
    (q : (project (skeleton M).inclusion T).app z = v) : Tests e v := by
  subst v
  intro a t
  refine ⟨(z.val a).app t,fun j => ?_,fun f _ => ((z.val a).natural f t).symm⟩
  exact congrArg (fun u : (maps M T).obj 0 => (u.val a).app t) (s j)

/-- Choices of the local lifts need no compatibility in the diagram index. -/
theorem sufficient (h : T.Splitting) (k : ∀ a, PureSite.Target 0 (T.obj a))
    (p : ∀ a, (M.obj a).obj (siteCat n).pt → False)
    (s : ∀ j, (project (skeleton M).inclusion T).app (e j) = atEnd v j)
    (u : Tests e v) : Acyclic (extendSpace e v) := by
  apply natural_split (skeleton M).inclusion (Pasting.Arc.border e)
    (Pasting.Arc.across v) h (Pasting.Arc.over _ _ _ s)
  intro a b f
  rw [endpoints,image]
  intro L W
  exact lift (fun j => (cross M T f).app (e j))
    ((cross (skeleton M).source T f).app v) (k a) (p b) (fun j =>
    (congrArg (cross (skeleton M).source T f).app (s j)).trans
      ((cross (skeleton M).source T f).natural _ v)) (across e v u f) W

theorem criterion (h : T.Splitting) (k : ∀ a, PureSite.Target 0 (T.obj a))
    (p : ∀ a, (M.obj a).obj (siteCat n).pt → False)
    (s : ∀ j, (project (skeleton M).inclusion T).app (e j) = atEnd v j) :
    Tests e v ↔ Acyclic (extendSpace e v) := by
  refine ⟨fun u => sufficient e v h k p s u,fun u => ?_⟩
  obtain ⟨z,l,r⟩ := edge (Classical.choice u.point)
  exact necessary e v l r

end UpperPaths
end
end WeakUnits.Theta.Indexed
