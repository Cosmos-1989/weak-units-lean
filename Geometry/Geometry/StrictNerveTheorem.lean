module
public import Geometry.SkeletonNerveComparison

@[expose] public section

/-! # Theorem 1.3 for the nerves of the actual disks, boundaries and skeleta -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
open StrictTower.Computad StrictTower.Computad.Boundaries Rewriting.Computad
noncomputable section
variable {z w : (theta 4).Obj} {I : Type} {X Y : Three.Obj}
    (S : test.Shell w) (B : test.Ball w) {d : GlobeFaces (Support.thetaSystem 4) z w}
    {a : I → Bool → Cell z X} {l : Three.Hom X Y} {t : I → Cell w Y}

open StrictTower.Globes
open StrictTower.Globes.Internal (Plane)

variable (P : Plane) {J : Type} (c : J → Bool → (StrictTower.Globes.cells 3 2).obj P.H)

def Attachments {T : Three.Obj} (k : Three.Hom P.H T) (u : J → (StrictTower.Globes.cells 3 3).obj T) : Prop :=
  Assembles shell₁ ball₁ faces₁ (X := P.D) (Y := P.L)
    (fun i e => (globular 3 0).name (P.v (P.a i e))) P.l (fun i => (globular 3 1).name (P.t i)) ∧
  Assembles shell₂ ball₂ faces₂ (X := P.L) (Y := P.H)
    (fun i e => (globular 3 1).name (P.b i e)) P.m (fun i => (globular 3 2).name (P.s i)) ∧
  Assembles shell₃ ball₃ faces₃ (X := P.H) (Y := T)
    (fun i e => (globular 3 2).name (c i e)) k (fun i => (globular 3 3).name (u i))

/-- Existence and independence of the choice of the free third skeleton.
The first two skeleta in the data can themselves be arbitrary free solutions. -/
theorem theorem_1_3 (s : P.Allowed c) :
    (∃ T, ∃ k : Three.Hom P.H T, ∃ u : J → (StrictTower.Globes.cells 3 3).obj T, Generated (n := 3) 2 k u c) ∧
    ∀ {T} (k : Three.Hom P.H T) (u : J → (StrictTower.Globes.cells 3 3).obj T),
      Generated (n := 3) 2 k u c → Attachments P c k u := by
  refine ⟨P.create_space c s,?_⟩
  intro T k u f
  have p := ThreePasting.cellwise P c k u s f
  exact ⟨strict_comparison _ _ p.1,strict_comparison _ _ p.2.1,strict_comparison _ _ p.2.2⟩

end
end WeakUnits.Geometry.Unital.Boundaries
