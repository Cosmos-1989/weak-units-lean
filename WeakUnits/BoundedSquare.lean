module
public import WeakUnits.BoundedPresentations

@[expose] public section

/-! # The bounded subarrow contains the prescribed square -/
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
theorem cancel {p q : Transform X Y} {r : Transform Y Z} (h : Mono r)
    (e : p.thenMap r = q.thenMap r) : p = q :=
  Transform.ext fun x n t => h x n (apply_eq e t)

theorem factor {i : Transform Y Z} (l : Mono i) (p : Transform X Z)
    (h : ∀ {x n} (t : (X.obj x).obj n), ∃ u, (i.val x).app u = (p.val x).app t) :
    ∃ q : Transform X Y, q.thenMap i = p := by
  refine ⟨⟨fun x => ⟨fun t => (h t).choose,?_⟩,?_⟩,Transform.ext fun _ _ t => (h t).choose_spec⟩
  · intro m n u t
    apply l x m
    rw [(h _).choose_spec,(i.val x).natural,(h _).choose_spec,(p.val x).natural]
  · intro x y n f t
    apply l x n
    rw [(h _).choose_spec,i.natural,(h _).choose_spec,p.natural]

namespace Data
variable (d : Data J A B X Y)

theorem restrict_arrow :
    ∃ p : Transform (d.code false).obj (d.code true).obj,
      p.thenMap (d.incl true) = (d.incl false).thenMap d.arrow :=
  factor (d.monic true) _ fun t => d.include_value (d.forward (d.included t))

def part := d.restrict_arrow.choose

theorem square : d.part.thenMap (d.incl true) = (d.incl false).thenMap d.arrow :=
  d.restrict_arrow.choose_spec

theorem restrict_side (b : Bool) :
    ∃ v : Transform (pairObj A B b) (d.code b).obj, v.thenMap (d.incl b) = d.side b :=
  factor (d.monic b) _ fun t => d.include_value (d.seed b t)

def sectionMap (b : Bool) := (d.restrict_side b).choose

theorem through (b : Bool) : (d.sectionMap b).thenMap (d.incl b) = d.side b :=
  (d.restrict_side b).choose_spec

theorem inside (u : Transform A B) (e : d.top.thenMap d.arrow = u.thenMap d.bottom) :
    (d.sectionMap false).thenMap d.part = u.thenMap (d.sectionMap true) := by
  apply cancel (d.monic true)
  exact Transform.ext fun x _ t =>
    (apply_eq d.square (((d.sectionMap false).val x).app t)).trans
      ((congrArg (d.arrow.val x).app (apply_eq (d.through false) t)).trans
        ((apply_eq e t).trans (apply_eq (d.through true) ((u.val x).app t)).symm))

end Data

end Bounded
end
end WeakUnits.Theta
