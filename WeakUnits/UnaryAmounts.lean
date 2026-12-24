module
public import WeakUnits.SheetWrapper

@[expose] public section

/-! # Portwise insertion amounts and their binary route code -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
open Band Panel
variable {G : U.Ends → Type} {x y z : Tile G} {D : Widths U} {m n : Nat}

structure Amount (G : U.Ends → Type) where
  inlet : Sigma G → Nat
  outlet : Sigma G → Nat

variable {a b : Sigma G}
namespace Amount
variable (R : Amount G)

def code (D : Widths U) : Code G Nat :=
  fun a => silent (R.inlet a) ++ bits D G a ++ silent (R.outlet a)

theorem conserves (D : Widths U) : SameDepth D (R.code D) := by
  intro a
  rw [code,List.sum_append,List.sum_append,silent_sum,silent_sum,Nat.zero_add,Nat.add_zero]
  rfl

theorem fixed (D : Widths U) (l : List (Sigma G))
    (e : ∀ a ∈ l, R.inlet a = 0 ∧ R.outlet a = 0) :
    l.flatMap (R.code D) = l.flatMap (bits D G) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨u,v⟩ := e a (by simp)
    rw [List.flatMap_cons,List.flatMap_cons,ih (fun b h => e b (List.mem_cons_of_mem _ h))]
    simp only [code,u,v,silent,List.replicate_zero,List.nil_append,List.append_nil]

end Amount

end Paths

end
end WeakUnits.Cells.Plane
