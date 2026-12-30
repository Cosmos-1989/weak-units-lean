module
public import Geometry.PureRelativeTheorem
public import Geometry.PlainChangeTheorem

@[expose] public section

/-! # Restriction of the two generator assignments with values in the given pure replacement -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
open Theta.Indexed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}
namespace Original

theorem joins_post {C : Theta.Cat} {W : Wide C} {D E T U : PositiveDiagram W}
    {v : D ⟶ E} {g : tensorValue D Δ[1] ⟶ T} {a b : E ⟶ T}
    (h : Joins v g a b) (m : T ⟶ U) : Joins v (g ≫ m) (a ≫ m) (b ≫ m) := by
  obtain ⟨u,h₀,h₁,e⟩ := h
  exact ⟨u ≫ m, by rw [← Category.assoc,h₀], by rw [← Category.assoc,h₁],
    by rw [← Category.assoc,e]⟩

abbrev induced (p : plain P ⟶ Z) (a : StrictMap (free₂ G) P) (D : Part (nerve₄ (free₂ G))) :=
  embedding D ≫ action (on₄ a) ≫ p

abbrev through (a : StrictInput G (extend Z)) (D : Part (nerve₄ (free₂ G))) :=
  scene a D ≫ eqToHom (recover Z)

theorem as_given (p : plain P ⟶ Z) (a : StrictMap (free₂ G) P)
    (D : Part (nerve₄ (free₂ G))) :
    through (input (label p) a) D = induced p a D := by
  unfold through induced
  rw [restricted_scene, label, Equiv.apply_symm_apply]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Original

end
end WeakUnits.Geometry.Sites.Prescribed
