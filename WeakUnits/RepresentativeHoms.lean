module
public import WeakUnits.CompleteFamily
public import WeakUnits.RepresentativeAdjoint

@[expose] public section

/-! # All four families of hom labels have complete targets and respect composition -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Outer (CompleteSegal)

include U in
theorem targetComplete (c : Outer.Rezk X) : CompleteSegal X := ⟨U.fibrant,c⟩

def CompleteHoms :=
  (∀ a x y, CompleteSegal (n := 3)
    (U.D.select₀.target U.D.good₁ (by decide) U.val₀ (a := a) x y)) ∧
  (∀ a x y, CompleteSegal (n := 2)
    (U.D.select₁.target U.D.good₂ (by decide) U.val₁ (a := a) x y)) ∧
  (∀ a x y, CompleteSegal (n := 1)
    (U.D.select₂.target U.D.good₃ (by decide) U.val₂ (a := a) x y)) ∧
  (∀ a x y, CompleteSegal (n := 0)
    (U.D.select₃.target U.D.good₄ (by decide) U.val₃ (a := a) x y))

theorem complete_homs (c : Outer.Rezk X) : U.CompleteHoms := by
  have d := (U.targetComplete c).family
  refine ⟨fun _ _ _ => (U.targetComplete c).hom _ _,?_,?_,?_⟩
  · rintro ⟨a,u,v⟩ x y
    exact d.next.hom (U.cmp₁.same_base (x := u) (y := v) x y)
  · rintro ⟨a,u,v⟩ x y
    exact d.next.next.hom (U.cmp₂.same_base (x := u) (y := v) x y)
  rintro ⟨a,u,v⟩ x y
  exact d.next.next.next.hom (U.cmp₃.same_base (x := u) (y := v) x y)

def Composes :=
  U.D.select₀.Compatible U.D.good₁ (by decide) U.val₀ 0 rfl ∧
  U.D.select₁.Compatible U.D.good₂ (by decide) U.val₁ 1 rfl ∧
  U.D.select₂.Compatible U.D.good₃ (by decide) U.val₂ 2 rfl ∧
  U.D.select₃.Compatible U.D.good₄ (by decide) U.val₃ 3 rfl

theorem composes : U.Composes := by
  have d := good U.fibrant (site 4)
  exact ⟨U.D.select₀.compatible_maps _ _ U.val₀ d rfl,
    U.D.select₁.compatible_maps _ _ U.val₁ d.next rfl,
    U.D.select₂.compatible_maps _ _ U.val₂ d.next.next rfl,
    U.D.select₃.compatible_maps _ _ U.val₃ d.next.next.next rfl⟩
end
end Representative
end WeakUnits.Rewriting.Construction
