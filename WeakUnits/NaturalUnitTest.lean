module
public import WeakUnits.CoherentMultiplication

@[expose] public section

/-! # Weak units tested by inverses in the mapping spaces of hom presheaves -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)

open RealizedProduct (Inverse)
variable {C : Cat} {X Y : Pre C}

theorem pointwise {f : Transform X Y} (a : Inverse f) (t : C.Obj) : HEquiv (f.val t) :=
  ⟨a.map.val t,
    Rect.Direct.component (p := f.thenMap a.map) (q := Transform.id _) a.left t,
    Rect.Direct.component (p := a.map.thenMap f) (q := Transform.id _) a.right t⟩

def Test (D : Binary h U a) (p : U.layer.X (bd x x)) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Nonempty (Inverse (left D p y))) ∧
    ∀ y : A.X a, Nonempty (Inverse (right D p y))

/-- Neither direction presupposes the existence of any weak unit. -/
theorem criterion (p : U.layer.X (bd x x)) : Test D p ↔ WeakUnit D p := by
  constructor
  · rintro ⟨e,l,r⟩
    exact ⟨e,fun y t => HEquiv.transport (compares_left D p y t)
      (pointwise (Classical.choice (l y)) t),fun y t => HEquiv.transport (compares_right D p y t)
        (pointwise (Classical.choice (r y)) t)⟩
  intro v
  have k (z w : A.X a) : InjectiveFibrant (H U z w) :=
    (Realization.complete _).fibrant.injective
  exact ⟨v.idem,fun y => ⟨RealizedProduct.inverse (k x y) (k x y)
    (fun t => HEquiv.transport (compares_left D p y t).symm (v.left y t))⟩,
    fun y => ⟨RealizedProduct.inverse (k y x) (k y x)
      (fun t => HEquiv.transport (compares_right D p y t).symm (v.right y t))⟩⟩

theorem definition_7_1 :
    Functorial (step h A U) ↔ Functorial U ∧
      (∀ a (x y z : A.X a), Preserves (comp h U x y z)) ∧
      ∀ a (D : Binary h U a) (x : A.X a), ∃ p : Cells.Hom U.layer x x, Test D p := by
  simp only [criterion]
  exact Tensor.definition_7_1

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
