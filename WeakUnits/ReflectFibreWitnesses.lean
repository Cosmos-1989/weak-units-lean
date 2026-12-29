module
public import WeakUnits.FibreWitnessMaps

@[expose] public section

/-! # Full faithfulness reflects equivalence of the specified objects -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

variable {I J K : Type}
namespace Rows
open Strings (endpoints)
variable {R : Rows C I} {D : Rows C J} {r : I → J}

namespace Mor
open Pasting.ComponentsOf (image_iff saturated)
variable {f : Mor R D r} (w : f.Weak)
include w

theorem Weak.reflect_side (u : Arrow 1 3) (z : Verts I 3) (a : I)
    (e : z ∘ atV u = repeated a)
    {t : (R.space z).obj 0} {s : (D.space (r ∘ z)).obj 0}
    (l : (D.space (r ∘ z)).cls ((f.act z).app t) = (D.space (r ∘ z)).cls s)
    (h : D.CompositeUnit u (r ∘ z) (r a) (congrArg (r ∘ ·) e) s) : R.CompositeUnit u z a e t := by
  apply (image_iff (f.units_square a) (w _ _) (w _ _) _).mp
  rw [f.side_square]
  let v := D.sideAt u (r ∘ z) (r a) (congrArg (r ∘ ·) e)
  exact saturated _ (((D.space (repeated (r a))).quotient_zero _).trans
    ((congrArg v.components l.symm).trans ((D.space (repeated (r a))).quotient_zero _).symm)) h

theorem Weak.related_iff (a b : I) : R.Related a b ↔ D.Related (r a) (r b) := by
  refine ⟨f.related,fun k => ?_⟩
  obtain ⟨s,h,g⟩ := (test_iff (R := D) _ _ _ (congrArg (r ∘ ·) (alternating_left a b))
    (congrArg (r ∘ ·) (alternating_right a b)) (alternating_map r a b)).mpr k
  obtain ⟨t,d⟩ := (w (alternating a b) C.pt).onto s
  exact ⟨t,w.reflect_side left _ _ (alternating_left a b) d h,
    w.reflect_side right _ _ (alternating_right a b) d g⟩

end Mor

end Rows
end
end WeakUnits.Theta.Positive.Rect.Algebra
