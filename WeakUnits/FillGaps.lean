module
public import WeakUnits.RectangleSlice
public import WeakUnits.PositiveCancellation

@[expose] public section

/-! # Completing an injective outer map to its interval without changing the inner parameter -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

def cover (a : Arrow m n) : Arrow a.span n :=
  Arrow.shift a.first (Nat.le_trans (Nat.le_of_eq a.endpoint) a.last_le)

theorem increasing {a : Arrow m n} (h : Inert a) : Increasing a :=
  Increasing.of_hits (covers h)

theorem inert_cover (a : Arrow m n) : Inert (cover a) := fun _ _ => rfl

theorem norm_inc {a : Arrow m n} (h : Increasing a) : Increasing a.norm :=
  Increasing.cancel (g := cover a) (a.factor.symm ▸ h)

abbrev Solid (f : Hom (block m x) S) := Inert f.outer

theorem fill (f : Hom (block m x) S) (h : W.step.has f) :
    ∃ g : Hom (block f.outer.span x) S, W.step.has g ∧ g.outer = cover f.outer ∧
      mul (uniform f.outer.norm (C.unit x)) g = f := by
  let a := f.outer
  have ac : Active a.norm := ⟨a.norm_first,a.norm_last⟩
  let i := fun j => (onto ac j).choose
  have hit (j) := (onto ac j).choose_spec
  have sub (j : Fin a.span) (k : Fin S.len) (u : Cross (cover a) j k) :
      Cross f.outer (i j) k := by
    have g : Cross (a.norm.comp (cover a)) (i j) k := compose_cross (hit j) u
    exact (congrArg (fun b => Cross b (i j) k) a.factor).mp g
  let g : Hom (block a.span x) S := ⟨cover a,fun j k u => f.inner (i j) k (sub j k u)⟩
  refine ⟨g,⟨increasing (inert_cover _),fun _ _ _ => h.2 _ _ _⟩,rfl,Hom.ext a.factor ?_⟩
  intro t k p q
  obtain ⟨j,r,s⟩ := split_cross (f := a.norm) (g := cover a) p
  refine (component (uniform a.norm (C.unit x)) g t j k r s p).trans ?_
  obtain rfl : t = i j := same_slot r (hit j)
  exact C.left _

theorem rigid {a : Arrow m n} (h : Active a) {f g : Hom (block n x) S}
    (u : Solid f) (v : Solid g)
    (e : mul (uniform a (C.unit x)) f = mul (uniform a (C.unit x)) g) : f = g := by
  have first (b : Arrow n S.len) : (a.comp b).first = b.first := by
    have l {p q} (r : p = q) (s : p ≤ n) (t : q ≤ n) : b.atV p s = b.atV q t := by
      subst q
      rfl
    exact l h.1 _ _
  have t : f.outer.first = g.outer.first := (first _).symm.trans
    ((congrArg (fun r => (Hom.outer r).first) e).trans (first _))
  refine Hom.ext (Arrow.ext fun i hi => (u i hi).trans
    ((congrArg (· + i) t).trans (v i hi).symm)) ?_
  intro j k p q
  obtain ⟨i,r⟩ := onto h j
  let z := uniform a (C.unit x)
  exact (C.left _).symm.trans (((component z f i j k r p (compose_cross r p)).symm.trans
    ((Support.Wreath.inner_eq e i k _ (compose_cross r q)).trans
      (component z g i j k r q (compose_cross r q)))).trans (C.left _))

end Rect
end Positive
end WeakUnits.Theta
