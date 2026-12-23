module
public import WeakUnits.LocalDK
public import WeakUnits.NativeOneSelection

@[expose] public section

/-! # The ordinary functor criterion with no choice of a strict inverse -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < 4}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}

namespace OneMap
variable {L : Layer A.next} {K : Layer A'.next}
    {D : FamilyOf (n := 1) (extend h (Native.constant L (site 0)))}
    {E : FamilyOf (n := 1) (extend h (Native.constant K (site 0)))}

def homMap (D : FamilyOf (n := 1) (extend h (Native.constant L (site 0))))
    (E : FamilyOf (n := 1) (extend h (Native.constant K (site 0))))
    {x y : A.X a} {u v : A'.X b} (f : Cells.Hom L x y → Cells.Hom K u v) :
    Marking.Hom (down D (bd x y)) (down E (bd u v)) :=
  ⟨⟨fun _ => Pasting.onDiscrete f,fun _ _ _ => rfl⟩,fun j => Fin.elim0 j⟩

abbrev node (L : Layer A.next) (x : A.X a) := String.point (Native.constant L (site 0)) x

abbrev edge (L : Layer A.next) {x y : A.X a} (f : Cells.Hom L x y) :=
  String.bead (N := Native.constant L (site 0)) (x := (theta 0).pt) f

def localMap (w : Marking.Hom (D a) (E b)) (u : A.X a → A'.X b)
    (v : ∀ x y, Cells.Hom L x y → Cells.Hom K (u x) (u y))
    (p : ∀ x, (w.map.val (theta 1).pt).app (m := 0) (node L x) = node K (u x))
    (q : ∀ x y f, (w.map.val (susp (theta 0).pt)).app (m := 0) (edge L (x := x) (y := y) f) =
      edge K (v x y f)) : LocalMap D a E b where
  map := w
  obj := u
  hom x y := homMap D E (v x y)
  onObj := p
  onHom := by rintro x y ⟨⟩ f; exact q x y f

def DK (h : d < 4) (u : A.X a → A'.X b)
    (v : ∀ x y, Cells.Hom L x y → Cells.Hom K (u x) (u y)) : Prop :=
  (∀ y, ∃ x, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) b (u x) y) ∧
  ∀ x y, Function.Injective (v x y) ∧ Function.Surjective (v x y)

theorem criterion (w : LocalMap D a E b) (c : Correct D) (e : Correct E) :
    Pointwise (send w.map) ↔
    DK (K := K) (L := L) h w.obj (fun x y => ((w.hom x y).map.val (theta 0).pt).app (m := 0)) := by
  rw [w.criterion c e,adjacent_last E e]
  exact and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun y =>
    SelectorZero.criterion (down D) (down E) _ _ (w.hom x y))

end OneMap

end Native.Labels
end
end WeakUnits.Cells
