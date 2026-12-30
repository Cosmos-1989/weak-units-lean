module
public import WeakUnits.StrictSubstitutionLaws

@[expose] public section

/-! # Strict identities and composites and determination by generators -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
open Rewriting.FreeTower.Substitution
theorem Preserves.identity (P : Internal.Computad) : Preserves P P (Three.one P.T) :=
  (realize_id P) ▸ (realizeMap (P := P) (Q := P)
    (Rewriting.Computad.Map₃.ident P.partitions.model)).property

theorem Preserves.comp {G : Three.Hom Q.T R.T} (u : Preserves P Q F) (v : Preserves Q R G) :
    Preserves P R (Three.mul F G) := by
  obtain ⟨m,d⟩ := u.names
  obtain ⟨n,e⟩ := v.names
  have k : (test.map F).seq (test.map G) = test.map (Three.mul F G) :=
    NatMap.ext fun s => Three.assoc s _ _
  exact Preserves.of_names (m := ⟨n.vertex ∘ m.vertex,n.edge ∘ m.edge,
    n.face ∘ m.face,n.block ∘ m.block⟩) (k ▸ d.seq e)

/-- Agreement on positive-dimensional generators cannot in general
determine a functor on isolated objects. Include the object function. -/
theorem determined {G : Three.Hom P.T Q.T}
    (u0 : ∀ i, (cells 3 0).map F (P.named₀ i) = (cells 3 0).map G (P.named₀ i))
    (u1 : ∀ i, (cells 3 1).map F (P.named₁ i) = (cells 3 1).map G (P.named₁ i))
    (u2 : ∀ i, (cells 3 2).map F (P.named₂ i) = (cells 3 2).map G (P.named₂ i))
    (u3 : ∀ i, (cells 3 3).map F (P.named₃ i) = (cells 3 3).map G (P.named₃ i)) :
    F = G := by
  have eq (j : Nat) (z : (cells 3 j).obj P.T)
      (h : (cells 3 j).map F z = (cells 3 j).map G z) :
      Three.mul ((globular 3 j).name z) F = Three.mul ((globular 3 j).name z) G :=
    ((globular 3 j).natural_name z F).symm.trans
      ((congrArg (globular 3 j).name h).trans ((globular 3 j).natural_name z G))
  apply first_tests.faithful
  apply P.partitions.space.agree Q.partitions.space.strict
  · apply P.partitions.plane.agree Q.partitions.space.strict
    · apply P.partitions.paths.agree Q.partitions.space.strict
      · apply point_test
        intro i
        have v := eq 0 (P.named₀ i) (u0 i)
        exact (congrArg (fun z => Three.mul z F) (P.at_point i).symm).trans
          (v.trans (congrArg (fun z => Three.mul z G) (P.at_point i)))
      intro i
      have w := eq 1 (P.named₁ i) (u1 i)
      exact (congrArg (fun z => Three.mul z F) (P.at_edge i).symm).trans
        (w.trans (congrArg (fun z => Three.mul z G) (P.at_edge i)))
    intro i
    have w := eq 2 (P.named₂ i) (u2 i)
    exact (congrArg (fun z => Three.mul z F) (P.at_face i).symm).trans
      (w.trans (congrArg (fun z => Three.mul z G) (P.at_face i)))
  intro i
  have w := eq 3 (P.named₃ i) (u3 i)
  exact w

end
end WeakUnits.StrictTower.Globes.Internal.Computad
