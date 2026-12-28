module
public import WeakUnits.UnitPairing

@[expose] public section

/-! # Pairing cells in the two prescribed boundary fibres -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)

variable (f : FaceMap R S) (g : FaceMap R T)
open Coord

def combine (U : Tower w S n) (V : Tower w T n) (a : D) :
    U.layer.X (f.map a) → V.layer.X (g.map a) → (product f g U V).obj.layer.X a := by
  cases U <;> cases V <;> exact Prod.mk

variable {U : Tower w S n} {V : Tower w T n}

theorem projections (a : D) (x : U.layer.X (f.map a)) (y : V.layer.X (g.map a)) :
    (head (product f g U V).fst).val a (combine f g U V a x y) = x ∧
    (head (product f g U V).snd).val a (combine f g U V a x y) = y := by
  cases U <;> cases V <;> exact ⟨rfl,rfl⟩

theorem combine_projections (a : D) (x : (product f g U V).obj.layer.X a) :
    combine f g U V a ((head (product f g U V).fst).val a x)
      ((head (product f g U V).snd).val a x) = x := by
  cases U <;> cases V <;> rfl

theorem combine_mult {i : Fin w} {a b c : D} (p : R.P i a b c)
    (x : U.layer.X (f.map a)) (y : V.layer.X (g.map a))
    (x' : U.layer.X (f.map b)) (y' : V.layer.X (g.map b)) :
    (product f g U V).obj.layer.op p (combine f g U V a x y) (combine f g U V b x' y') =
    combine f g U V c (U.layer.op (f.joint p) x x') (V.layer.op (g.joint p) y y') := by
  cases U <;> cases V <;> rfl

theorem combine_equiv (r : U.Recursive) (s : V.Recursive)
    (a : D) (x x' : U.layer.X (f.map a)) (y y' : V.layer.X (g.map a)) :
    equivalent (product f g U V).obj a (combine f g U V a x y) (combine f g U V a x' y') ↔
      equivalent U _ x x' ∧ equivalent V _ y y' := by
  rw [equivalent_pair f g r s,(projections f g a x y).1,(projections f g a x' y').1,
    (projections f g a x y).2,(projections f g a x' y').2]

end
end WeakUnits.Cells.Native.Tower.Tensor
