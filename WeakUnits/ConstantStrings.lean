module
public import WeakUnits.StringEquivalence

@[expose] public section

/-! # The simplicial space of strings of identity arrows -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

variable {r : Nat}

namespace StringDiagram
variable {P Q R : StringDiagram r}

def stationary (K : Simp) (r : Nat) : StringDiagram r :=
  ⟨K,fun _ => K,fun _ => identity K,fun _ => identity K⟩

def repeatPoint (K : Simp) (r : Nat) : SimpIso K (stationary K r).strings where
  to := ⟨fun t => ⟨fun _ => t,fun _ => t,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  inv := (stationary K r).vertex 0
  left _ := rfl
  right := by
    intro n z
    have e (i : Fin (r+1)) : z.vertex 0 = z.vertex i := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i h => exact h.trans ((z.left i).symm.trans (z.right i))
    exact Entry.ext e (fun i => (e _).trans (z.left i).symm)

theorem stationary_kan (K : Simp) : KanFibration (identity K) :=
  fun _ _ _ q e => ⟨q,e.symm,rfl⟩


end StringDiagram
end WeakUnits.Pasting
