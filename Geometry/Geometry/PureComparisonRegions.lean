module
public import Geometry.PureComparisonInput

@[expose] public section

/-! # Actual endpoint comparisons over factor-closed families and their nested inclusions -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
open Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}
variable (L : Alphabet N I) (F : Domains (pureNerve N) V Y R)

structure Regions (q : Fin 2 → (nerve Y ⟶ Z)) : Prop where
  whole : Prescribed.Comparison (includePart (top (F.part L.core)))
    (fun j => embedding (full Y) ≫ q j)
  family : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Prescribed.Comparison (includePart ((F.part L.core).left (F.part (sections d))))
      (fun j => embedding (regionOf L F d) ≫ q j)
  between : ∀ {D G : Alphabet.Word N → Prop} (d : Closed D) (g : Closed G)
    (i : Below (regionOf L F d) (regionOf L F g)),
    Prescribed.Comparison (includePart i) (fun j => embedding (regionOf L F g) ≫ q j)
  finish : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Prescribed.Comparison (includePart (top (regionOf L F d)))
      (fun j => embedding (full Y) ≫ q j)

theorem regions (q : Fin 2 → (nerve Y ⟶ Z)) (e : target R = Z)
    (v : AllRegions L F (fun j => q j ≫ eqToHom e.symm)) : Regions L F q := by
  subst Z
  simp only [eqToHom_refl,Category.comp_id] at v
  exact ⟨v.whole,v.family,v.between,v.finish⟩

end
end WeakUnits.Geometry.Sites.Prescribed
