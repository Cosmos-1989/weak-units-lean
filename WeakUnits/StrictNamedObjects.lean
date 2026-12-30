module
public import WeakUnits.NamedStrictImages
public import WeakUnits.PrincipalStrata

@[expose] public section

/-! # The zero-dimensional condition on a strict map is automatic -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
open Rewriting.FreeTower
noncomputable section
variable {P Q R : Internal.Computad} {F : Three.Hom P.T Q.T}
theorem principal_inj (P : Internal.Computad) (r : Nat) :
    Function.Injective (P.principalCell r) := by
  intro a b h
  let p := (topGlobe 3).arrow (disk 3 r)
  obtain ⟨s,k⟩ := thetaGlobeSplit 3 p (disk_globe 3 r) ((topGlobe 3).active _)
  have left (z : (cells 3 r).obj P.T) :
      P.nerve.res s (P.principalCell r z) = (globular 3 r).name z := by
    change P.nerve.res s (P.nerve.res p ((globular 3 r).name z)) = _
    exact (P.nerve.comp s p _).trans
      ((congrArg (fun v => P.nerve.res v ((globular 3 r).name z)) k).trans (P.nerve.ident _))
  have e := (left a).symm.trans ((congrArg (P.nerve.res s) h).trans (left b))
  exact ((globular 3 r).read_name _).symm.trans
    ((congrArg (globular 3 r).read e).trans ((globular 3 r).read_name _))

theorem all_points (P : Internal.Computad) : Function.Surjective P.named₀ := by
  intro z
  have h : (description 3).HasDimension (P.principalCell 0 z) 0 :=
    ⟨Nat.zero_le _,⟨(description 3).principal (disk 3 0),(globular 3 0).name z,rfl⟩,fun _ _ _ => Nat.zero_le _⟩
  obtain ⟨i,u⟩ := (P.zero _).mp h
  exact ⟨i,P.principal_inj 0 u⟩

/-- Nothing needs to be assumed about the images of the objects. -/
theorem preserves_iff : Preserves P Q F ↔
    (∀ i, ∃ j, (cells 3 1).map F (P.named₁ i) = Q.named₁ j) ∧
    (∀ i, ∃ j, (cells 3 2).map F (P.named₂ i) = Q.named₂ j) ∧
    (∀ i, ∃ j, (cells 3 3).map F (P.named₃ i) = Q.named₃ j) := by
  refine ⟨fun h => ⟨h.edge,h.face,h.block⟩,?_⟩
  rintro ⟨a,b,c⟩
  exact ⟨fun i => (Q.all_points ((cells 3 0).map F (P.named₀ i))).imp
    fun _ e => e.symm,a,b,c⟩

end
end WeakUnits.StrictTower.Globes.Internal.Computad
