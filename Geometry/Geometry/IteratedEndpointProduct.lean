module
public import Geometry.IteratedRowIsomorphism
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public section

/-! # Products of the actual degree-zero row and the terminal object in the preceding category -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
open Tamsamani.Transfer
namespace Level
variable (L : Level n) {X Y : L.Stage}
def alongIso {C : Type 1} [Category.{0} C] {I : Type} {A B : I → C}
    {Z : C} (q : ∀ i, Z ⟶ A i) (k : IsLimit (Fan.mk Z q)) (e : ∀ i, A i ≅ B i) :
    IsLimit (Fan.mk Z fun i => q i ≫ (e i).hom : Fan B) :=
  (IsLimit.postcomposeHomEquiv
    (CategoryTheory.Discrete.natIso (F := CategoryTheory.Discrete.functor A)
      (G := CategoryTheory.Discrete.functor B) fun i => e i.as) _).symm k

abbrev one := L.view.strictInv.obj (Ends.star n)

def terminal : IsTerminal L.one :=
  IsTerminal.isTerminalObj L.view.strictInv _ (Ends.terminal n)

variable (X : L.Stage) (m : ℕ)

abbrev tuples :=
  L.view.strictInv.obj (Ends.family (Ends.constant (L.inside X) m))

def vertex (i : Fin (m+1)) : L.tuples X m ⟶ X.obj.obj (op ⦋0⦌) :=
  L.view.strictInv.map (Ends.evaluation (Ends.constant (L.inside X) m) i) ≫
    (L.atDegree X 0).hom

def tupleLimit : IsLimit (Fan.mk (L.tuples X m) (L.vertex X m) :
    Fan (fun _ : Fin (m+1) => X.obj.obj (op ⦋0⦌))) :=
  alongIso _ (isLimitFanMkObjOfIsLimit L.view.strictInv _ _
    (Ends.fanLimit (Ends.constant (L.inside X) m))) (fun _ => L.atDegree X 0)

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
