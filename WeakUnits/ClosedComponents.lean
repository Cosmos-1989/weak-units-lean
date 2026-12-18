module
public import WeakUnits.ComponentRestriction

@[expose] public section

/-! # A union of components is injective on components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {R : Sub B} {f : Map X Y}

theorem Closed.lift_path (s : Closed S) {x y : X.obj 0} (e : Components.Path X.edges x y)
    (a : S.has x) (b : S.has y) :
    S.toSimp.cls ⟨x,a⟩ = S.toSimp.cls ⟨y,b⟩ := by
  induction e with
  | step r =>
    obtain ⟨v,rfl,rfl⟩ := r
    have h := s (X.quotient.natural (const 0 0) v) a
    exact Quotient.sound (Components.Path.step (G := S.toSimp.edges) ⟨⟨v,h⟩,rfl,rfl⟩)
  | rev _ i => exact (i b a).symm
  | concat r _ i j =>
    have u := s ((X.quotient_zero _).trans ((Quotient.sound r).trans
      (X.quotient_zero _).symm)) a
    exact (i a u).trans (j u b)

theorem Closed.one (s : Closed S) {x y : S.toSimp.obj 0}
    (e : X.cls x.val = X.cls y.val) : S.toSimp.cls x = S.toSimp.cls y :=
  s.lift_path (Quotient.exact e) x.property y.property

end ComponentsOf
end WeakUnits.Pasting
