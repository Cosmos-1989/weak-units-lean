module
public import WeakUnits.SegalStringLocalization
public import WeakUnits.PresentedRetracts
public import WeakUnits.MixedTupleClosure
public import WeakUnits.RowFunctorial

@[expose] public section

/-! # Inner hom objects in arbitrary presented models, including complete iterated Segal spaces -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Inner
variable {R : Pre C → Prop} {X : Pre C} (Q : Theory R)

def presented : Inner C where
  holds X := R (Row.fibrantModel X)
  respect s t f w := Q.invariant (Row.fibrantMap f) (Row.replace_fibrant s)
    (Row.replace_fibrant t) fun x => (Row.replace_iff f x).mpr (w x)

theorem agrees (k : InjectiveFibrant X) :
    (presented Q).holds X ↔ R X :=
  (Q.invariant (Row.replace X) k (Row.replace_fibrant (Site.object_kan k))
    (Row.replace_equiv X)).symm

theorem compare {Y : Pre C} (u : ∀ x, KanObject (X.obj x)) (h : R Y)
    (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) :
    (presented Q).holds X :=
  ((presented Q).respect u (Site.object_kan (Q.fibrant h)) f w).mpr
    ((agrees Q (Q.fibrant h)).mpr h)

theorem products {I : Type} {F : I → Pre C}
    (k : ∀ i x, KanObject ((F i).obj x)) (h : ∀ i, (presented Q).holds (F i)) :
    (presented Q).holds (Assembly.fullProd F) := by
  apply compare Q (fun x => Pasting.Families.kan (fun i => k i x))
    (Mixed.products Q (E := fun i => Row.fibrantModel (F i)) h)
    (Assembly.gather (fun i => (Assembly.project F i).thenMap (Row.replace (F i))))
  intro x
  exact Pasting.Families.equiv (f := fun i => (Row.replace (F i)).val x)
    (fun i => Row.replace_equiv (F i) x) (fun i => k i x)
    (fun i => Site.object_kan (Row.replace_fibrant (k i)) x)

theorem all_strings {I : Type} {D : Rows C I} (h : D.Algebra (presented Q))
    (z : Verts I n) : (presented Q).holds (D.obj z) := by
  have e := (Rows.algebra_iff _ _).mp h
  exact ((presented Q).respect (D.kan _) (fun x => Pasting.Families.kan
    (fun i => D.kan (Rows.edge z i) x)) (D.spine z) (e.1 z)).mpr
      (products Q (F := fun i => D.obj (Rows.edge z i))
        (fun i => D.kan (Rows.edge z i)) (fun _ => e.2 _))

def complete (n r : Nat) := presented (Mixed.Presentation.theory n r)
def truncated (n r : Nat) := presented (Mixed.Presentation.bounded n r)

end Inner

end
end WeakUnits.Theta.Positive.Rect.Algebra
