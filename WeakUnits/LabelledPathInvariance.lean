module
public import WeakUnits.DKCompletionLocalization
public import WeakUnits.EnlargeComparison

@[expose] public section

/-! # Invariance of the labelled equivalence and hom tests along object paths -/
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

namespace Diagram
variable {D : Diagram C}
open Labels.System (Weak comp)

abbrev Obj (A : Diagram C) := (objects A).obj 0
abbrev onObj (f : A.Hom B) : Obj A → Obj B := Map.app (m := 0) f.base

abbrev Equivalent (A : Diagram C) (x y : Obj A) := (rows A 0).Related x y

theorem equivalent_path (A : Diagram C) {x y u v : Obj A}
    (l : (objects A).cls x = (objects A).cls u) (h : (objects A).cls y = (objects A).cls v) :
    Equivalent A x y ↔ Equivalent A u v := by
  obtain ⟨p,a,b⟩ := Pasting.Families.lift_eq A.parameter.kan l
  obtain ⟨q,c,d⟩ := Pasting.Families.lift_eq A.parameter.kan h
  subst x u y v
  have r (i : Fin 2) := Rows.Mor.Weak.related_iff
    (f := restrict A (Pasting.Cylinder.const i 0)) (restrict_weak _ _) p q
  exact (r 0).symm.trans (r 1)

def At (f : A.Hom B) (z : Points (objects A) n k) :=
  ∀ x, HEquiv (f.val.val (cell A z x))

theorem at_restrict (f : A.Hom B) (u : Arrow l k) (z : Points (objects A) n k) :
    At f z ↔ At f ((objects A).act u ∘ z) := by
  apply forall_congr'
  intro x
  have d : HEquiv (B.values.res ((Labels.change ((tuples C).map f.base)).map
      (vertical A u z x))) :=
    vertical_weak B u x (Map.app f.base ∘ z) (Map.app f.base ∘ (objects A).act u ∘ z)
      (funext fun i => (Map.natural f.base u (z i)).symm)
  have e : (f.val.val (cell A z x)).thenMap
      (B.values.res ((Labels.change ((tuples C).map f.base)).map (vertical A u z x))) =
      (A.values.res (vertical A u z x)).thenMap
        (f.val.val (cell A ((objects A).act u ∘ z) x)) :=
    Map.ext fun t => (restrict_map f u z x t).symm
  have a := restrict_weak A u z x
  exact ⟨fun h => HEquiv.cancel_left a (e ▸ h.comp d),
    fun h => HEquiv.cancel_right d (e.symm ▸ a.comp h)⟩

theorem at_component (f : A.Hom B) {z w : Points (objects A) n 0}
    (h : (Power (objects A) n).cls z = (Power (objects A) n).cls w) :
    At f z ↔ At f w := by
  have d : Components.Path (Power (objects A) n).edges z w := Quotient.exact h
  clear h
  induction d with
  | step e =>
    obtain ⟨t,rfl,rfl⟩ := e
    exact (at_restrict f (Pasting.Cylinder.const 0 0) t).symm.trans
      (at_restrict f (Pasting.Cylinder.const 1 0) t)
  | rev _ e => exact e.symm
  | concat _ _ e g => exact e.trans g

end Diagram
end
end WeakUnits.Theta.Positive.Rect.Algebra
