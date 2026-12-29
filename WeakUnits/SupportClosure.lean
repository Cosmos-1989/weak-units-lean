module
public import WeakUnits.SupportEvaluation

@[expose] public section

/-! # Closure under formation and decomposition of trees and under the inverse data -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded
open Pasting.Restriction
variable {A B : Pre C} {b : Bool}
namespace Data
variable (d : Data J A B X Y)
theorem node {a : Raw.Input J (pairObj X Y b) i}
    (l : ∀ {y m} (u : ((J i).src.obj y).obj m), d.Reach b (a u))
    (t : ((J i).dst.obj x).obj n) (g : ¬ (J i).Old t) :
    d.Reach b (.add i a t g) := by
  refine ⟨.node i (fun u => (l u).choose) t g,?_⟩
  rw [eval]
  exact assembled (fun u => (l u).choose_spec) t g

theorem branch {a : Raw.Input J (pairObj X Y b) i}
    {t : ((J i).dst.obj x).obj n} {g : ¬ (J i).Old t}
    (l : d.Reach b (.add i a t g)) (u : ((J i).src.obj y).obj m) :
    d.Reach b (a u) := by
  obtain ⟨r,h⟩ := l
  refine ⟨.branch i u r,?_⟩
  rw [eval,h,Option.bind_some]
  exact child_node u

theorem back {r : ((free J Y).obj x).obj n} (l : d.Reach true r.val) :
    d.Reach false (((d.witness x).back.app r).val) := by
  obtain ⟨t,h⟩ := l
  refine ⟨.back t,?_⟩
  rw [eval,h,Option.bind_some,inverse,dite_eq_left r.property]
  rfl

theorem left {r : ((free J X).obj x).obj n} (l : d.Reach false r.val)
    (s : List Bool) (u : Arrow n 1) :
    d.Reach false (((d.witness x).left.run s r u).val) := by
  obtain ⟨t,h⟩ := l
  refine ⟨.sweep s u t,?_⟩
  rw [eval,h,Option.bind_some,travel,dite_eq_left r.property]
  rfl

theorem right {r : ((free J Y).obj x).obj n} (l : d.Reach true r.val)
    (s : List Bool) (u : Arrow n 1) :
    d.Reach true (((d.witness x).right.run s r u).val) := by
  obtain ⟨t,h⟩ := l
  refine ⟨.sweep s u t,?_⟩
  rw [eval,h,Option.bind_some,travel,dite_eq_left r.property]
  rfl

end Data
end Bounded
end
end WeakUnits.Theta
