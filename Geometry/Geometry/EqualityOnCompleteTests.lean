module
public import Geometry.CompleteTests
public import WeakUnits.ReverseResolution

@[expose] public section

/-! # Detect equality after localization on the full mapping simplicial sets -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
variable {A B C D : Diagram.{u}}

open Rezk.Kan (Invertible Homotopic atEnd evaluate)
open Tamsamani.Transfer (cylinder)
universe w z

variable {R S T : Diagram.{1}}

open Rezk.Kan (restrict)

theorem maps_homotopic {f g : R ⟶ S} (e : realizeHo.map f = realizeHo.map g) (d : Complete T) :
    Large.Path (pre f T) (pre g T) := by
  have h := (identified (reflector.map f) (reflector.map g)).mp
    ((reflect_map f).symm.trans ((congrArg inclusionHo.map e).trans (reflect_map g)))
  have k := ((rlp _ _).mp (universal S d)).invertible
  exact Large.path
    (f := restrict (readMap f) (read T)) (g := restrict (readMap g) (read T))
    (k.reflect_pre ((h.before (read T)).zero.post (restrict (readMap (insert R)) (read T))))

theorem identified_iff {f g : R ⟶ S} :
    realizeHo.map f = realizeHo.map g ↔
      ∀ T : Diagram.{1}, Complete T → Large.Path (pre f T) (pre g T) := by
  refine ⟨fun e _ d => maps_homotopic e d,?_⟩
  intro h
  have p := Large.homotopic
    (f := restrict (readMap f) (read (reflection S)))
    (g := restrict (readMap g) (read (reflection S))) (h _ (reflected S))
  have a := (identified (f ≫ insert S) (g ≫ insert S)).mpr
    (p.pre (Rezk.Kan.name (readMap (insert S)))).values
  apply inclusionHo.map_injective
  rw [reflect_map,reflect_map]
  apply (unique_extension R (reflected S)).injective
  exact (project.map_comp _ _).symm.trans (a.trans (project.map_comp _ _))

theorem on_inverse {f : R ⟶ S} {g : S ⟶ R}
    (e : realizeHo.map f ≫ realizeHo.map g = 𝟙 _) (d : Complete T) :
    Large.Path (𝟙 (Mapping R T)) (pre g T ≫ pre f T) :=
  maps_homotopic (f := 𝟙 R) (g := f ≫ g)
    ((realizeHo.map_id _).trans (e.symm.trans (realizeHo.map_comp f g).symm)) d

end
end WeakUnits.Geometry.Bisimplicial
