module
public import WeakUnits.PointResolutions
public import WeakUnits.TensorReductionArrows

@[expose] public section

variable {width : Nat}

/-! # Cancellable actions on the one-dimensional generators of J₂ -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

theorem direction {i : Fin width} {r s t : (vertex d width).Ends}
    (p : (vertex d width).next.P i r s t) : i.val = d := by
  cases p with
  | low q => exact False.elim q
  | top h => exact h

def semigroup (d : Nat) (H : Type) (op : H → H → H)
    (assoc : ∀ u v w, op (op u v) w = op u (op v w)) : Layer (vertex d width).next where
  X _ := H
  op _ := op
  laws := by
    refine ⟨fun _ _ _ _ => assoc,?_⟩
    intro i j a b c e f g r s t ij p q l
    exact (Fin.ne_of_lt ij (Fin.ext ((direction l).trans (direction p).symm))).elim

variable {C : Category.{0,0}} {T : Tensor C} {e : C.Obj} (v : T.Reduction e)

def actions (T : Tensor C) (e : C.Obj) (d : Nat) :=
  semigroup (width := width) d (T.Reduction e) Tensor.Reduction.prod Tensor.Reduction.assoc

def power {b : (vertex d width).Ends} (t : (Words d width).X b) : T.Reduction e :=
  extension (actions (width := width) T e d) (G := fun _ => Unit) (fun _ _ => v) b t

theorem power_mul {i : Fin width} {r s t : (vertex d width).Ends}
    (p : (vertex d width).next.P i r s t) (u : (Words d width).X r) (w : (Words d width).X s) :
    power v ((Words d width).op p u w) = (power v u).prod (power v w) :=
  (free_extension (actions (width := width) T e d) (G := fun _ => Unit) (fun _ _ => v)).1 p u w

theorem power_gen (b : (vertex d width).Ends) : power v (gen (vertex d width) b) = v := rfl

theorem arrow_power {i : Fin width} {r s t : (vertex d width).Ends}
    (c : T.Cancellable e) (p : (vertex d width).next.P i r s t)
    (u u' : (Words d width).X r) (w w' : (Words d width).X s) :
    HEq ((power v ((Words d width).op p u w)).arrow (power v ((Words d width).op p u' w')) c)
      (T.map ((power v u).arrow (power v u') c) ((power v w).arrow (power v w') c)) := by
  rw [power_mul,power_mul]
  exact heq_of_eq ((power v u).arrow_prod (power v u') c (power v w) (power v w')).symm

theorem other_output {i : Fin width} {r s t t' : B} (Y : Layer S)
    (p : S.P i r s t) (q : S.P i r s t') (u : Y.X r) (v : Y.X s) :
    HEq (Y.op p u v) (Y.op q u v) := by
  cases S.unique p q
  rfl

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
