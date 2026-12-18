module
public import WeakUnits.NativeHoms

@[expose] public section

/-! # Maps of all the marked hom diagrams and their tests for equivalence -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related EquivAll)
open Realization (Pointwise)

variable {u} (e : StrictMap.Unital u)

include e

theorem keeps₀ : Labels.Preserves (onAll u) (D₀ U) (D₀ V) :=
  fun _ => (marked e).keep

theorem keeps₁ : Labels.Preserves (onFirst u) (D₁ U) (D₁ V) :=
  Labels.next (n := 3) (h := by decide) (p := (onObjects u.obj)) (m := onFirst u) (D := D₀ U) (D' := D₀ V) (keeps₀ e)

theorem keeps₂ : Labels.Preserves (onSecond u) (D₂ U) (D₂ V) :=
  Labels.next (n := 2) (h := by decide) (p := u.one) (m := onSecond u) (D := D₁ U) (D' := D₁ V) (keeps₁ e)

theorem keeps₃ : Labels.Preserves (onThird u) (D₃ U) (D₃ V) :=
  Labels.next (n := 1) (h := by decide) (p := u.two) (m := onThird u) (D := D₂ U) (D' := D₂ V) (keeps₂ e)

theorem keeps₄ : Labels.Preserves (onLast u) (D₄ U) (D₄ V) :=
  Labels.next (n := 0) (h := by decide) (p := u.three) (m := onLast u) (D := D₃ U) (D' := D₃ V) (keeps₃ e)

variable (k : HomComparison U) (l : HomComparison V)
include k l

theorem criterion₀ : EquivAll (keeps₀ e) ↔
    (onObjects u.obj).OntoMod (fun _ => StrictMap.rel0 V) ∧ EquivAll (keeps₁ e) :=
  (Labels.layer_criterion (n := 3) (h := by decide) (p := (onObjects u.obj)) (m := onFirst u) (D := D₀ U) (D' := D₀ V)
    (keeps₀ e) k.hom₁ l.hom₁).trans
    (and_congr_left' (iff_of_eq (congrArg (onObjects u.obj).OntoMod l.rel₀)))

theorem criterion₁ : EquivAll (keeps₁ e) ↔
    u.one.OntoMod V.rel1 ∧ EquivAll (keeps₂ e) :=
  (Labels.layer_criterion (n := 2) (h := by decide) (p := u.one) (m := onSecond u) (D := D₁ U) (D' := D₁ V)
    (keeps₁ e) k.hom₂ l.hom₂).trans
    (and_congr_left' (iff_of_eq (congrArg u.one.OntoMod l.rel₁)))

theorem criterion₂ : EquivAll (keeps₂ e) ↔
    u.two.OntoMod V.rel2 ∧ EquivAll (keeps₃ e) :=
  (Labels.layer_criterion (n := 1) (h := by decide) (p := u.two) (m := onThird u) (D := D₂ U) (D' := D₂ V)
    (keeps₂ e) k.hom₃ l.hom₃).trans
    (and_congr_left' (iff_of_eq (congrArg u.two.OntoMod l.rel₂)))

theorem criterion₃ : EquivAll (keeps₃ e) ↔
    u.three.OntoMod V.rel3 ∧ EquivAll (keeps₄ e) :=
  (Labels.layer_criterion (n := 0) (h := by decide) (p := u.three) (m := onLast u) (D := D₃ U) (D' := D₃ V)
    (keeps₃ e) k.hom₄ l.hom₄).trans
    (and_congr_left' (iff_of_eq (congrArg u.three.OntoMod l.rel₃)))

end FourNerve
end Native
end
end WeakUnits.Cells
