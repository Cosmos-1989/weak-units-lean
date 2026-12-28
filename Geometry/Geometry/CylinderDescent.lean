module
public import Geometry.MarkedCylinderLegs

@[expose] public section

/-! # Descent from the two ends with no injectivity condition on the marks -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

variable (u : Transform (tube A) T) (p : Transform X T) (q : Transform (lower A) T)
    (l : (endMap A 0).thenMap u = (selected A).thenMap p)
    (r : (endMap A 1).thenMap u = (collapse A).thenMap q)

include l r in
def value {x n} : A.PartAt x n → (T.obj x).obj n :=
  Quot.lift (fun s => match s with
    | .base t => (p.val x).app t
    | .bottom a f => (q.val x).app ⟨a,f⟩
    | .tube a f v => (u.val x).app (⟨a,f⟩,v)) (by
      intro s t h
      cases h with
      | start a f =>
        exact congrArg (fun k : Transform (upper A) T => (k.val x).app (m := n) ⟨a,f⟩) l
      | finish a f =>
        exact congrArg (fun k : Transform (upper A) T => (k.val x).app (m := n) ⟨a,f⟩) r)

include l r in
def glue : Transform A.attach T where
  val x :=
    { app := value A u p q l r
      natural := by
        intro m n f t
        refine Quot.inductionOn t ?_
        intro s
        cases s with
        | base y => exact (p.val x).natural f y
        | bottom a g => exact (q.val x).natural f ⟨a,g⟩
        | tube a g v => exact (u.val x).natural f (⟨a,g⟩,v) }
  natural := by
    intro x y n f t
    refine Quot.inductionOn t ?_
    intro s
    cases s with
    | base z => exact p.natural f z
    | bottom a g => exact q.natural f ⟨a,g⟩
    | tube a g v => exact u.natural f (⟨a,g⟩,v)

theorem determines {u v : Transform A.attach T}
    (b : (segment A).thenMap u = (segment A).thenMap v)
    (p : A.inclusion.thenMap u = A.inclusion.thenMap v)
    (d : (bottom A).thenMap u = (bottom A).thenMap v) : u = v := by
  apply Transform.ext
  intro x n t
  refine Quot.inductionOn t ?_
  intro s
  cases s with
  | base y => exact congrArg (fun k : Transform X T => (k.val x).app y) p
  | bottom a g =>
    exact congrArg (fun k : Transform (lower A) T => (k.val x).app (m := n) ⟨a,g⟩) d
  | tube a g w =>
    exact congrArg (fun k : Transform (tube A) T => (k.val x).app (m := n) (⟨a,g⟩,w)) b

end Cylinders
end
end WeakUnits.Geometry.Sites
