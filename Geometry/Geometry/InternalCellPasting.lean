module
public import Geometry.CorepresentedTriples
public import WeakUnits.InternalComputadExistence

@[expose] public section

/-! # Theorem 1.3 with the ordinary wire hypothesis and strict internal generating cells -/
namespace WeakUnits.Geometry.Unital.ThreePasting
open CategoryTheory Limits Opposite
open Theta Theta.Site StrictTower.Computad Rewriting.Computad
open Sites.FreeAttachment
noncomputable section
variable {X Y : StrictTower.Computad.Three.Obj} {z w : (theta 4).Obj} {I : Type}

open StrictTower.Globes
open StrictTower.Globes.Internal (Plane)

variable (P : Plane) {J : Type} (c : J → Bool → (cells 3 2).obj P.H)
    {T : Three.Obj} (k : Three.Hom P.H T) (u : J → (cells 3 3).obj T)

/-- The three comparisons are taken with the actual prescribed cells of each skeleton. -/
def CellComparisons (P : Plane) (c : J → Bool → (cells 3 2).obj P.H)
    {T : Three.Obj} (k : Three.Hom P.H T) (u : J → (cells 3 3).obj T) : Prop :=
  Comparison faces₁ (X := P.D) (Y := P.L)
    (fun i e => (globular 3 0).name (P.v (P.a i e))) P.l (fun i => (globular 3 1).name (P.t i)) ∧
  Comparison faces₂ (X := P.L) (Y := P.H)
    (fun i e => (globular 3 1).name (P.b i e)) P.m (fun i => (globular 3 2).name (P.s i)) ∧
  Comparison faces₃ (X := P.H) (Y := T)
    (fun i e => (globular 3 2).name (c i e)) k (fun i => (globular 3 3).name (u i))

theorem cellwise (w : P.Allowed c) (f : Generated (n := 3) 2 k u c) :
    CellComparisons P c k u := by
  let Q := P.extend c w f
  have h := theorem_1_3 Q.tower
  have e : (fun i b => Q.tower.D.vertex (Q.tower.a i b)) =
      (fun i b => (globular 3 0).name (P.v (P.a i b))) :=
    funext fun i => funext fun b => Discrete.vertex P.points (P.a i b)
  exact ⟨e ▸ h.1,h.2⟩

/-- The side condition quantifies over the two-dimensional histories
before specifying a choice of the free third skeleton. -/
theorem theorem_1_3_cells (w : P.Allowed c) :
    (∃ T, ∃ k : Three.Hom P.H T, ∃ u : J → (cells 3 3).obj T, Generated (n := 3) 2 k u c) ∧
    ∀ {T} (k : Three.Hom P.H T) (u : J → (cells 3 3).obj T),
      Generated (n := 3) 2 k u c → CellComparisons P c k u :=
  ⟨P.create_space c w,fun k u => cellwise P c k u w⟩

end
end WeakUnits.Geometry.Unital.ThreePasting
