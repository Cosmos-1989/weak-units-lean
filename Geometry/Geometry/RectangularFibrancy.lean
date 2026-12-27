module
public import Geometry.DiagonalCylinder

@[expose] public section

/-! # Injective fibrancy of the bisimplicial nerve of an arbitrary quasicategory -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{u} 1} {X Y Z : SSet.{max 1 u}}

open Tamsamani.Transfer (cylinder)
open Joyal.Prism (endAt Good)

def bottom (U : Part B) (j : Fin 2) : Hom B (tube U j).obj :=
  ⟨fun x => ⟨(atTime j _,x),Or.inr rfl⟩,fun _ _ _ => rfl⟩

def wall (U : Part B) (j : Fin 2) : Hom (cylinder U.obj) (tube U j).obj :=
  ⟨fun x => ⟨(x.1,x.2.val),Or.inl x.2.property⟩,fun _ _ _ => rfl⟩

theorem tube_assemble (U : Part B) (j : Fin 2) {D : Space.{v} 1}
    (a : Hom (tube U j).obj D) (v : Hom (cylinder B) D)
    (e : (atEnd j B).comp v = (bottom U j).comp a)
    (w : (cylinderMap (incl U)).comp v = (wall U j).comp a) :
    (incl (tube U j)).comp v = a := by
  apply Hom.ext
  rintro p k ⟨⟨t,x⟩,h⟩
  change U.has x ∨ t = atTime j k at h
  rcases h with r|rfl
  · exact app_eq w (p := p) (k := k) (t,⟨x,r⟩)
  exact app_eq e x

theorem tube_fill [X.Quasicategory] (U : Part B) (j : Fin 2)
    (a : Hom (tube U j).obj (nerve X)) :
    ∃ v : Hom (cylinder B) (nerve X), (incl (tube U j)).comp v = a := by
  let g := (bottom U j).comp a
  let f := (wall U j).comp a
  have e : Joyal.Prism.endAt _ j ≫ time f = onDiag (incl U) ≫ read g := rfl
  obtain ⟨t,b,s,h⟩ := Joyal.lift_at _ _ _ j e (time_good f)
  obtain ⟨v,rfl⟩ := realize_time t h j (by rw [b]; exact read_respects g)
  refine ⟨v,tube_assemble U j a v (read_injective ?_) (time_inj ?_)⟩
  · exact (time_at v j).symm.trans b
  exact (time_pre v _).symm.trans s

theorem fibrant (T : SSet.{1}) [T.Quasicategory] : Fibrant (nerve T) := by
  rintro _ ⟨B,U,j,rfl⟩ a b _
  obtain ⟨v,e⟩ := tube_fill U j a
  exact ⟨v,e,rfl⟩

end
end WeakUnits.Geometry.Rectangular
