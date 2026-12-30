module
public import WeakUnits.RealizedClassEvaluation

@[expose] public section

/-! # The ordinary category of components of realized homs in Definition 7.1 -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open RealizedProduct (Same)
open Pasting.Translation (on_equal on_equal')
variable (r : (step h A U).Recursive) {i j k l : A.X a}

namespace Classes

def identity (i : A.X a) : Arrows U i i :=
  arrow U (all_weak r D i).choose

theorem identity_iff (p : U.layer.X (bd i i)) :
    arrow U p = identity D r i ↔ WeakUnit D p :=
  (equal r p _).trans (unit_class r.tail D (all_weak r D i).choose_spec p).2.symm

theorem is_unit (p : U.layer.X (bd i i)) :
    arrow U p = identity D r i ↔ UnitCell h U p :=
  (identity_iff D r p).trans (weak_iff r D p)

theorem left (u : Arrows U i j) : product D (identity D r i) u = u := by
  obtain ⟨x,rfl⟩ := onto U i j u
  unfold identity
  rw [product_arrow D r]
  exact (equal r _ _).mpr (((weak_iff r D _).mp (all_weak r D i).choose_spec).1 j x)

theorem right (u : Arrows U i j) : product D u (identity D r j) = u := by
  obtain ⟨x,rfl⟩ := onto U i j u
  unfold identity
  rw [product_arrow D r]
  exact (equal r _ _).mpr (((weak_iff r D _).mp (all_weak r D j).choose_spec).2 i x)

def category (D : Binary h U a) (r : (step h A U).Recursive) : Ordinary.Category.{0,0} where
  Obj := A.X a
  Hom := Arrows U
  one := identity D r
  mul := product D
  left := left D r
  right := right D r
  assoc := assoc D r

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
