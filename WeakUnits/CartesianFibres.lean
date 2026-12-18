module
public import WeakUnits.EquivalenceOnFibres
public import WeakUnits.RelativeFibreTest

@[expose] public section

/-! # Fibrewise test for a cartesian square over a Kan base -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Over
open Arc (fibre)
variable {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
  {x : A.obj 0} {y : B.obj 0} (w : g.app x = y)

open MappingPath

def Cartesian : Prop := ∀ x, HEquiv (map a b h (x := x) (y := g.app x) rfl)

theorem cartesian_iff (l : KanFibration a) (k : KanFibration b) (u : KanObject A) :
    Cartesian a b h ↔ HEquiv (Fork.pair f a h) := by
  let r := Fork.last b g
  let z := Fork.pair f a h
  have t : KanFibration r := right_kan k
  have e : HEquiv (identity A) := ⟨identity _,.refl _,.refl _⟩
  have j : ∀ {m} (x : X.obj m), r.app (z.app x) = (identity A).app (a.app x) := fun _ => rfl
  constructor
  · intro c
    apply by_fibres a r j l t u u e
    intro x
    exact HEquiv.cancel_right (first_equiv (p := b) (q := g) x) (c x)
  intro c x
  exact (equiv a r j (show (identity A).app x = x from rfl) l t u u c e).comp
    (first_equiv (p := b) (q := g) x)


end Over
end WeakUnits.Pasting
