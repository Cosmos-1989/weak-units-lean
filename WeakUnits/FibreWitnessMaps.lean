module
public import WeakUnits.FibreWitnesses

@[expose] public section

/-! # Transport and reflection of inverse witnesses by maps on labelled strings -/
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

def InverseTest (R : Rows C I) (z : Verts I 3) (a b : I) (l : z ∘ atV left = repeated b)
    (h : z ∘ atV right = repeated a) :=
  ∃ t : (R.space z).obj 0, R.CompositeUnit left z b l t ∧ R.CompositeUnit right z a h t

theorem test_iff (a b : I) (z : Verts I 3) (l : z ∘ atV left = repeated b)
    (h : z ∘ atV right = repeated a) (e : z = alternating a b) :
    R.InverseTest z a b l h ↔ R.Related a b := by
  cases e
  exact Iff.rfl

namespace Mor
open Pasting.ComponentsOf (image_iff move_image saturated)
variable (f : Mor R D r)

abbrev act (z : Verts I n) : Map (R.space z) (D.space (r ∘ z)) :=
  (f.val z).val C.pt

theorem units_square (a : I) (t : (R.space (singleObject a)).obj m) :
    (f.act (repeated a)).app ((R.units a).app t) =
      (D.units (r a)).app ((f.act (singleObject a)).app t) :=
  SmallObject.apply_eq (f.natural (Arrow.drop 1) (singleObject a)) t

theorem side_square (u : Arrow 1 3) (z : Verts I 3) (a : I) (e : z ∘ atV u = repeated a)
    (t : (R.space z).obj 0) :
    (f.act (repeated a)).app ((R.sideAt u z a e).app t) =
      (D.sideAt u (r ∘ z) (r a) (congrArg (r ∘ ·) e)).app ((f.act z).app t) :=
  SmallObject.apply_eq (named_natural f u z (repeated a) e) t

theorem composite {u : Arrow 1 3} {z : Verts I 3} {a : I} {e : z ∘ atV u = repeated a}
    {t : (R.space z).obj 0} (h : R.CompositeUnit u z a e t) :
    D.CompositeUnit u (r ∘ z) (r a) (congrArg (r ∘ ·) e) ((f.act z).app t) := by
  unfold CompositeUnit
  rw [← f.side_square u z a e]
  exact move_image (f.units_square a) h

include f in
theorem related {a b : I} (h : R.Related a b) : D.Related (r a) (r b) := by
  obtain ⟨t,l,v⟩ := h
  exact (test_iff (R := D) _ _ _ (congrArg (r ∘ ·) (alternating_left a b))
    (congrArg (r ∘ ·) (alternating_right a b)) (alternating_map r a b)).mp
    ⟨(f.act _).app t,f.composite l,f.composite v⟩

end Mor

end Rows
end
end WeakUnits.Theta.Positive.Rect.Algebra
