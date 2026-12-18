module
public import WeakUnits.MapsOnFibres
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Comparison of fibres in a square of isomorphisms -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Over
variable {a : Map X A} {b : Map Y B} {x : A.obj 0} {y : B.obj 0}

theorem along_iso (i : SimpIso X Y) (j : SimpIso A B)
    (h : ∀ {n} (u : X.obj n), b.app (i.to.app u) = j.to.app (a.app u))
    (w : j.to.app x = y) :
    HEquiv (map a b h w) := by
  apply HEquiv.of_trivial
  apply Over.trivial
  apply TrivialFibration.of_bijective
  · exact fun n _ _ e => i.one n (congrArg Fork.Pair.fst e)
  intro n t
  refine ⟨i.inv.app t.fst,Fork.Pair.ext (i.right t.fst) (j.one n ?_)⟩
  exact (h _).symm.trans ((congrArg b.app (i.right t.fst)).trans t.meet)

def reflexive (K : Simp) : SimpIso K K := ⟨identity _,identity _,fun _ => rfl,fun _ => rfl⟩

end Over
end WeakUnits.Pasting
