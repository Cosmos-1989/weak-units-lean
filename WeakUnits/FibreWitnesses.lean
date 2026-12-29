module
public import WeakUnits.IteratedAlgebraTheorem

@[expose] public section

/-! # A two-sided inverse test at prescribed object labels -/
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

/-- Change the displayed target tuple without changing the ordinal map. -/
def named (R : Rows C I) (u : Arrow m n) (z : Verts I n) (v : Verts I m)
    (e : z ∘ atV u = v) : Transform (R.obj z) (R.obj v) :=
  e ▸ R.res u z

theorem named_natural (f : Mor R D r) (u : Arrow m n) (z : Verts I n) (v : Verts I m)
    (e : z ∘ atV u = v) :
    (R.named u z v e).thenMap (f.val v) = (f.val z).thenMap
      (D.named u (r ∘ z) (r ∘ v) (congrArg (r ∘ ·) e)) := by
  cases e
  exact f.natural u z

abbrev singleObject (a : I) : Verts I 0 := fun _ => a
abbrev repeated (a : I) : Verts I 1 := fun _ => a
def alternating (a b : I) : Verts I 3 := fun i => if i.val % 2 = 0 then b else a

abbrev left : Arrow 1 3 := endpoints 0 2 (by decide) (by decide)
abbrev right : Arrow 1 3 := endpoints 1 3 (by decide) (by decide)

theorem alternating_left (a b : I) : alternating a b ∘ atV left = repeated b :=
  funext (Tuple.two (P := fun i => alternating a b (atV left i) = b) rfl rfl)

theorem alternating_right (a b : I) : alternating a b ∘ atV right = repeated a :=
  funext (Tuple.two (P := fun i => alternating a b (atV right i) = a) rfl rfl)

theorem alternating_map (r : I → J) (a b : I) :
    r ∘ alternating a b = alternating (r a) (r b) := by
  funext i
  simp only [alternating,Function.comp_apply]
  split <;> rfl

abbrev space (R : Rows C I) (z : Verts I m) := (R.obj z).obj C.pt
abbrev units (R : Rows C I) (a : I) : Map (R.space (singleObject a)) (R.space (repeated a)) :=
  (R.res (Arrow.drop 1) (singleObject a)).val C.pt

abbrev sideAt (R : Rows C I) (u : Arrow 1 3) (z : Verts I 3) (a : I)
    (e : z ∘ atV u = repeated a) : Map (R.space z) (R.space (repeated a)) :=
  (R.named u z (repeated a) e).val C.pt

def CompositeUnit (R : Rows C I) (u : Arrow 1 3) (z : Verts I 3) (a : I)
    (e : z ∘ atV u = repeated a) (t : (R.space z).obj 0) : Prop :=
  (R.units a).saturation.has ((R.sideAt u z a e).app t)

def Related (R : Rows C I) (a b : I) : Prop :=
  ∃ t : (R.space (alternating a b)).obj 0,
    R.CompositeUnit left _ b (alternating_left a b) t ∧
    R.CompositeUnit right _ a (alternating_right a b) t

end Rows
end
end WeakUnits.Theta.Positive.Rect.Algebra
