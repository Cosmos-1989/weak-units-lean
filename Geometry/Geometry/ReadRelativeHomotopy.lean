module
public import Geometry.VaryingChangeSource
public import Geometry.PlainLabels

@[expose] public section

/-! # Reading a prescribed homotopy on an ordinary subpresheaf -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue Fills)
open Diagrams.Families renaming tensorMap → paramMap
open Theta Theta.Site Theta.Positive
open Inert (domain includePart)
noncomputable section
variable {C : Theta.Cat} {W : Wide C} {U : SetPre (Augmented.cat W)}
  {D : Part U} {Y : Pre (Augmented.cat W)}
  {b : Fin 2 → (nerve U ⟶ target Y)}
  {a : tensorValue (domain D) Δ[1] ⟶ target Y}

/-- The two maps are given on the nerve itself. Agreement on the
subpresheaf uses the actual tensor with the standard interval. -/
structure Reading (D : Part U) (b : Fin 2 → (nerve U ⟶ target Y))
    (a : tensorValue (domain D) Δ[1] ⟶ target Y) where
  empty : U.obj none → False
  ends : Fin 2 → (Site.space (full U) Y).obj 0
  path : (Site.space D Y).obj 1
  left : ∀ j, (total U).hom ≫ b j = vertices (fun t _ => empty t) Y (ends j)
  right : tracks (fun t _ => empty t) Y path = a
  agrees : ∀ j, (select Y (top D)).app (ends j) = Pasting.Arc.atEnd path j

def reading (s : U.obj none → False) (b : Fin 2 → (nerve U ⟶ target Y))
    (a : tensorValue (domain D) Δ[1] ⟶ target Y)
    (d : ∀ j, embedding D ≫ b j = time _ j ≫ a) : Reading D b a := by
  let vx := vertices (A := full U) (fun t _ => s t) Y
  let tr := tracks (A := D) (fun t _ => s t) Y
  let e := fun j => vx.symm ((total U).hom ≫ b j)
  let g := tr.symm a
  have l (j) : (total U).hom ≫ b j = vx (e j) := (vx.apply_symm_apply _).symm
  have r : tr g = a := tr.apply_symm_apply _
  refine ⟨s,e,g,l,r,fun j => ?_⟩
  apply (vertices (A := D) (fun t _ => s t) Y).injective
  refine (along_vertex (fun t _ => s t) (fun t _ => s t) (top D) (e j)).trans ?_
  refine Eq.trans ?_ (at_time (fun t _ => s t) g j)
  change includePart (top D) ≫ vx (e j) = time _ _ ≫ tr g
  rw [← l,r,← Category.assoc]
  exact d j

end
end WeakUnits.Geometry.Sites.Prescribed
