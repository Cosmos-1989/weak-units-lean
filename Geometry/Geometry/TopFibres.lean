module
public import Geometry.ThetaDiagrams

@[expose] public section

/-! # Top cells as simplicial subcomplexes cut out by the two face maps -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Positive.Outer (CompleteSegal)
open Positive.Realization
open Positive.Rect.Multi (Top truncated)
variable {n : ℕ} {A B : Full (theta n)}

open SSet
variable {S : Support C} {d : Height S} {z w : C.Obj}

def fixed (F : Full C) (r : Rim d z w) (p : ParallelPair S z ((read F).level 0)) :
    (F.obj (op w)).Subcomplex where
  obj i := {t | ∀ e, ((read F).act (r.face e)).app (m := i.unop.len) t =
    ((read F).obj z).constant (p.side e) i.unop.len}
  map f t h := by
    let a := operator f.unop
    let b := (r.fibre (read F) p).act a ⟨t,h⟩
    have e := b.property
    change ∀ j, ((read F).act (r.face j)).app
      ((F.obj (op w)).map (simplexHom (operator f.unop)).op t) = _ at e
    rw [simplexHom_operator,Quiver.Hom.op_unop] at e
    exact e

theorem mem_fixed (r : Rim d z w) (p : ParallelPair S z ((read F).level 0))
    (i : SimplexCategoryᵒᵖ) (x : (F.obj (op w)).obj i) :
    x ∈ (fixed F r p).obj i ↔ ∀ e, ((F.map (opHom (r.face e))).app i) x =
      (SSet.const (X := F.obj (op w)) (Y := F.obj (op z)) (p.side e)).app i x := Iff.rfl

theorem zero_fixed (r : Rim d z w) (F : Full C) :
    (∀ p, Small.ZeroType (fixed F r p : SSet)) ↔ r.ZeroFibres (read F) :=
  forall_congr' fun _ => Small.zero_iff _

def Truncated {n : ℕ} (A : Full (theta n)) : Prop :=
  match n, A with
  | 0, F => Small.ZeroType (F.obj (op ()))
  | n+1, F => ∀ p, Small.ZeroType (fixed F (topRim n) p : SSet)

theorem truncated_iff (A : Full (theta n)) : Truncated A ↔ Top (read A) := by
  cases n with
  | zero => exact Small.zero_iff _
  | succ n => exact zero_fixed (topRim n) A

def spaces (n : ℕ) : ObjectProperty (Full (theta n)) :=
  fun F => Complete F ∧ Truncated F

end Sites

end
end WeakUnits.Geometry
