module
public import WeakUnits.SphericalTruncation
public import WeakUnits.EndKan
public import WeakUnits.TruncatedEquivalence

@[expose] public section

/-! # Function complexes into a discrete simplicial set -/

namespace WeakUnits.Pasting
open Theta.DiscreteTarget (point bare)
open Fillers (terminate basepoint)
open Skeleta
noncomputable section
variable {K L X Y : Simp} {n : Nat}

namespace Functions
variable {D : Type}

/-- Evaluation at a constant value of the simplex parameter. -/
def atZero (u : (functions K (discrete D)).obj n) : Map K (discrete D) where
  app {m} x := u.app (x,(Arrow.drop m).comp (Arrow.pick 0))
  natural a x := u.natural a (x,(Arrow.drop _).comp (Arrow.pick 0))

theorem at_vertex (u : (functions K (discrete D)).obj n) (x : K.obj 0) (i : Arrow 0 n) :
    u.app (x,i) = (atZero u).app x := by
  have a (j : Arrow 0 n) : u.app (m := 0) (x,j) = u.app (K.constant x n,Arrow.ident n) := by
    have h : K.act j (K.constant x n) = x :=
      (K.constant_natural x j).trans (K.constant_zero _)
    exact (congrArg (fun z => u.app (m := 0) (z,j)) h.symm).trans
      (u.natural j (K.constant x n,Arrow.ident n))
  exact (a i).trans (a _).symm

theorem value (u : (functions K (discrete D)).obj n) {m} (x : K.obj m) (i : Arrow m n) :
    (atZero u).descend (K.quotient.app x) = u.app (x,i) := by
  let j : Arrow 0 m := Arrow.pick 0
  exact (at_vertex u (K.act j x) (j.comp i)).symm.trans (u.natural j (x,i))

theorem atZero_natural {m} (f : Arrow m n) (u : (functions K (discrete D)).obj n) :
    (atZero ((functions K (discrete D)).act f u)).descend = (atZero u).descend := by
  funext c
  obtain ⟨x,rfl⟩ := K.quotient_onto 0 c
  exact (value _ x (Arrow.pick 0)).trans (value u x ((Arrow.pick 0).comp f)).symm

def discreteIso (K : Simp) (D : Type) :
    SimpIso (functions K (discrete D)) (discrete (K.components → D)) where
  to := ⟨fun u => (atZero u).descend,atZero_natural⟩
  inv := ⟨fun p => ⟨fun x => p (K.quotient.app x.1),fun a x =>
    congrArg p (K.quotient.natural a x.1)⟩,fun _ _ => rfl⟩
  left u := Map.ext fun x => value u x.1 x.2
  right := by
    intro n p
    funext c
    exact Quotient.inductionOn c fun x => congrArg p (K.quotient_zero x)

end Functions

end
end WeakUnits.Pasting
