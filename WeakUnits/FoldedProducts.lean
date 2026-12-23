module
public import WeakUnits.TupleColumns

@[expose] public section

/-! # Products of complete diagrams and transfer of top hom truncation -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Ordinary (RelFun Relative)
open Ordinary Rezk
open Tamsamani.Recursive (Closed homotopyLeg)

open Pasting (Truncated)
open Outer (ob)
open Outer.Action (hom)

open Tuple (Points fibre)

open Assembly (fullProd project gather)
open Pasting.Families (pi)
variable {I : Type} {E : I → Pre (product n)} {R : Pre (product (n+1))}

theorem Fold.pull (h : Fold n Z) (k : InjectiveFibrant U)
    (p : Transform U Z) (w : ∀ x, HEquiv (p.val x)) : Fold n U := by
  obtain ⟨f,e⟩ := Row.span p (Transform.id U) w
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩) k
  exact forward h.extend k ((evaluation Z).thenMap f) (fun t => (h.counit t).comp (e t))

theorem Fold.products (h : ∀ i, Fold n (E i)) : Fold n (fullProd E) := by
  have c := Assembly.complete (Y := fun i => extension (E i)) (fun i => (h i).extend)
  apply forward c (Assembly.injective fun i => (h i).injective)
    (gather fun i => (project (fun i => multi (extension (E i))) i).thenMap (evaluation (E i)))
  intro t
  exact Pasting.Families.equiv (f := fun i => (evaluation (E i)).val t)
    (fun i => (h i).counit t)
    (fun i => object_kan (h i).extend.fibrant.injective _) (fun i => object_kan (h i).injective _)

theorem TopHoms.pull (k : InjectiveFibrant U) (l : InjectiveFibrant Z)
    (p : Transform U Z) (w : ∀ x, HEquiv (p.val x)) (h : TopHoms Z) : TopHoms U := by
  induction n with
  | zero => exact Truncated.pull (object_kan k _) (w _) h
  | succ n ih =>
    intro z
    exact ih (Tuple.injective k z) (Tuple.injective l (Tuple.send p z))
      (Tuple.induced p z) (Tuple.induced_equiv p k l w z) (h _)

theorem truncated_prod {D : I → Simp} (h : ∀ i, Truncated (D i)) : Truncated (pi D) :=
  Pasting.TrivialFibration.truncated (D := ∀ i, (D i).components)
    (p := Pasting.Families.map (fun i => (D i).quotient))
    (Pasting.Families.lift (f := fun i => (D i).quotient) h)
end Multi
end
end Rect

end Positive
end WeakUnits.Theta
