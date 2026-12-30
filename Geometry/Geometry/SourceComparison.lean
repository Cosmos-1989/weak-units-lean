module
public import Geometry.VaryingChangeSource
public import Geometry.SingleRelativeComparison

@[expose] public section

/-! # Extension on the original pure nerve itself and on every factor-closed family -/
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
    {q : Fin 2 → (nerve Y ⟶ Z)}

structure Relative (q : Fin 2 → (nerve Y ⟶ Z)) : Prop where
  whole : Prescribed.Comparison (embedding (F.part L.core)) q
  family : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Prescribed.Comparison (includePart ((F.part L.core).left (F.part (sections d))))
      (fun j => embedding (regionOf L F d) ≫ q j)
  between : ∀ {D G : Alphabet.Word N → Prop} (d : Closed D) (g : Closed G)
    (i : Below (regionOf L F d) (regionOf L F g)),
    Prescribed.Comparison (includePart i) (fun j => embedding (regionOf L F g) ≫ q j)
  finish : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Prescribed.Comparison (embedding (regionOf L F d)) q

theorem full_to_nerve (A : Part Y)
    (e : Prescribed.Comparison (includePart (top A)) (fun j => embedding (full Y) ≫ q j)) :
    Prescribed.Comparison (embedding A) q :=
  transport (total Y) (include_embedding (top A)) (fun _ => rfl) e

theorem relative (p : Regions L F q) : Relative L F q :=
  ⟨full_to_nerve _ p.whole,p.family,p.between,fun d => full_to_nerve _ (p.finish d)⟩

end
end WeakUnits.Geometry.Sites.Prescribed
