module
public import Geometry.SelectedComponents

@[expose] public section

/-! # Injectivity and image of the map on components for a full union of components -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open Tamsamani (atVertex)
open Select (Test)
namespace Selected
open Select (part)
open Tamsamani (edges cls)
open SSet (π₀ mapπ₀)
variable {X : Tamsamani.Space.{1} 0} (P : Test X)

theorem paths {x y : X.pt () 0} (e : WeakUnits.Components.Path (edges X ()) x y)
    (h : (part P).has x) (k : (part P).has y) :
    cls (n := 0) (part P).obj (p := ()) ⟨x,h⟩ = cls (n := 0) (part P).obj (p := ()) ⟨y,k⟩ := by
  induction e with
  | step w =>
    obtain ⟨a,rfl,rfl⟩ := w
    have p : (part P).has a := Select.closed P (Tamsamani.Delta.point 0) a h
    exact Quotient.sound (WeakUnits.Components.Path.step (G := edges (part P).obj ())
      ⟨⟨a,p⟩,rfl,rfl⟩)
  | rev _ ih => exact (ih k h).symm
  | @concat a b c u _ l r =>
    have j : (part P).has b := (Select.vertex P b).mpr
      ((P.invariant (Quotient.sound u)).mp ((Select.vertex P a).mp h))
    exact (l h j).trans (r j k)

theorem injective : Function.Injective (mapπ₀ (sub P).ι) := by
  intro p q e
  obtain ⟨x,rfl⟩ := π₀.mk_surjective p
  obtain ⟨y,rfl⟩ := π₀.mk_surjective q
  have g : cls (n := 0) X (p := ()) x.val = cls (n := 0) X (p := ()) y.val :=
    (Large.componentEquiv X).injective e
  exact congrArg (Large.componentEquiv (part P).obj)
    (paths P (Quotient.exact g) x.property y.property)

theorem image (x : (Large.nerve X) _⦋0⦌) :
    π₀.mk x ∈ Set.range (mapπ₀ (sub P).ι) ↔ P.holds x := by
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨y,rfl⟩ := π₀.mk_surjective p
    have g : cls (n := 0) X (p := ()) y.val = cls (n := 0) X (p := ()) x :=
      (Large.componentEquiv X).injective e
    exact (P.invariant g).mp ((Select.vertex P y.val).mp y.property)
  exact fun h => ⟨π₀.mk (X := (sub P : SSet)) ⟨x,(Select.vertex P x).mpr h⟩,rfl⟩

end Selected
end
end WeakUnits.Geometry.Localization
