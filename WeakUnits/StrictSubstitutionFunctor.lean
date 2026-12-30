module
public import WeakUnits.ReadBackSubstitution
public import WeakUnits.StrictDecompositionLifting

@[expose] public section

/-! # A generator substitution determines an actual strict functor -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
open Rewriting.FreeTower.Substitution
theorem Preserves.of_names {m : Names P.partitions Q.partitions}
    (h : Keeps m (test.map F)) : Preserves P Q F := by
  apply preserves_iff.mpr
  refine ⟨fun i => ⟨m.edge i,?_⟩,fun i => ⟨m.face i,?_⟩,fun i => ⟨m.block i,?_⟩⟩
  · have e := ((globular 3 1).natural_name (P.named₁ i) F).trans
      ((congrArg (fun z => Three.mul z F) (P.at_edge i)).trans
        ((h.edge i).trans (Q.at_edge _).symm))
    exact ((globular 3 1).read_name _).symm.trans
      ((congrArg (globular 3 1).read e).trans ((globular 3 1).read_name _))
  · have e := ((globular 3 2).natural_name (P.named₂ i) F).trans
      ((congrArg (fun z => Three.mul z F) (P.at_face i)).trans
        ((h.face i).trans (Q.at_face _).symm))
    exact ((globular 3 2).read_name _).symm.trans
      ((congrArg (globular 3 2).read e).trans ((globular 3 2).read_name _))
  have e := ((globular 3 3).natural_name (P.named₃ i) F).trans (h.block i)
  exact ((globular 3 3).read_name _).symm.trans
    ((congrArg (globular 3 3).read e).trans ((globular 3 3).read_name _))

abbrev Maps (P Q : Internal.Computad) := {F : Three.Hom P.T Q.T // Preserves P Q F}
abbrev Substitutions (P Q : Internal.Computad) := Substitution P.partitions Q.partitions

def realizeMap (s : Substitutions P Q) : Maps P Q := by
  let e := first_tests.full (X := P.T) (Y := Q.T) (Substitution.read s)
  exact ⟨e.choose, Preserves.of_names (m := Substitution.names s)
    (e.choose_spec.symm ▸ Substitution.keeps s)⟩

theorem realizeMap_spec (s : Substitutions P Q) :
    test.map (realizeMap (P := P) (Q := Q) s).val = Substitution.read s :=
  (first_tests.full (X := P.T) (Y := Q.T) (Substitution.read s)).choose_spec

end
end WeakUnits.StrictTower.Globes.Internal.Computad
