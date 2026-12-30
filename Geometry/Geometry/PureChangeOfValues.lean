module
public import Geometry.PureChangedScenes
public import WeakUnits.ChangedStrictMaps

@[expose] public section

/-! # Comparison of strict maps after freely substituting new two-cells -/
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
open Changes

theorem before (p : plain P ⟶ Z) (a : StrictMap (free₂ G) P)
    (D : Part (nerve₄ (free₂ G))) :
    induced p a D ≫ eqToHom (recover Z).symm = scene (input (label p) a) D := by
  rw [← as_given]
  unfold through
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem after (p : plain P ⟶ Z) (a : StrictMap (free₂ G) P)
    (t : Values a) (D : Part (nerve₄ (free₂ G))) :
    induced p (Changes.change a t) D ≫ eqToHom (recover Z).symm =
      scene ((input (label p) a).replace t) D := by
  rw [before, input_changed]

theorem undo {U : Pure} (g : U ⟶ Z) :
    (g ≫ eqToHom (recover Z).symm) ≫ eqToHom (recover Z) = g := by
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Original

end
end WeakUnits.Geometry.Sites.Prescribed
