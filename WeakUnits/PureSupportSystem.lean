module
public import WeakUnits.PureDecomposition

@[expose] public section

/-! # Support calculus on pure shapes and positive maps -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {U : Subsite W}

def system (r : Closed S U) : Support (allowed U) where
  active := active S U
  inert := inert S U
  globe := globe S U
  size := size S U
  active_id := by
    intro a
    cases a with
    | none => trivial
    | some a => exact S.active_id a.val
  inert_id := by
    intro a
    cases a with
    | none => trivial
    | some a => exact S.inert_id a.val
  active_mul := active_mul
  inert_mul := inert_mul
  inert_cancel := cancel
  mono q _ _ h := mono q h
  factor := r.factor
  lift := r.lift
  subglobe := by
    intro x y b h g
    cases x <;> cases y
    · trivial
    · cases b
    · exact False.elim h
    exact S.subglobe h g
  le := by
    intro x y b h
    cases x <;> cases y
    · exact Nat.le_refl _
    · cases b
    · exact False.elim h
    exact S.le h
  rigid := rigid

abbrev coord (U : Subsite W) (x : Shape U) : (allowed U).Obj := some x
abbrev leg (U : Subsite W) {x y : Shape U} (f : C.hom x.val y.val) (h : W.has f) :
    (allowed U).hom (coord U x) (coord U y) := ⟨f,h⟩

theorem image (r : Closed S U) {x y : Shape U} (f : C.hom x.val y.val) (h : W.has f) :
    (system r).image (leg U (x := x) (y := y) f h) =
      some ⟨S.image f,r.image f h x.property⟩ := by
  obtain ⟨i,j,e⟩ := S.spec f
  let z : Shape U := ⟨S.image f,r.image f h x.property⟩
  let a := leg U (x := x) (y := z) (S.principal f) (r.cancel (r.embed _ j) (e.symm ▸ h))
  let b := leg U (x := z) (y := y) (S.embed f) (r.embed _ j)
  obtain ⟨p,q,v⟩ := (system r).spec (leg U (x := x) (y := y) f h)
  exact ((system r).unique (f := a) (g := b) p q i j (v.trans (Subtype.ext e.symm))).1
end Augmented

namespace PureSite
open Augmented

theorem closed (n : Nat) : Closed (Support.thetaSystem n) (region n) where
  embed := inert_mem n
  cancel := hereditary n
  image _ h p := Rect.pure_support n _ h p

abbrev siteCat (n : Nat) := allowed (region n)
def system (n : Nat) : Support (siteCat n) := Augmented.system (closed n)
end PureSite

end
end WeakUnits.Theta.Positive
