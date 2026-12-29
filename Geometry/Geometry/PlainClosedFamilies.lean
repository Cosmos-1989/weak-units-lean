module
public import Geometry.PlainLabels
public import Geometry.FullComparisonTheorem

@[expose] public section

/-! # Relative comparisons on closed families, on nested pairs and on the whole nerve -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

open Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}}

theorem emptyPart (d : Y.obj none → False) (A : Part Y) : Concrete.NoExtra A :=
  fun t _ => d t

variable (L : Alphabet N I) (F : Domains (pureNerve N) V Y R)

structure AllRegions (q : Fin 2 → (nerve Y ⟶ target R)) : Prop where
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

theorem all_regions (r : Y.obj none → False) (q : Fin 2 → NatMap Y (R.level 0))
    (h : Extension.Comparison L F (fun j => (q j).label)) :
    AllRegions L F (fun j => Prescribed.labels r R (q j)) := by
  let m := emptyPart r
  exact ⟨realize (m _) (m _) _ _ h.whole,
    fun d => realize (m _) (m _) _ _ (h.family d),
    fun d g i => realize (m _) (m _) i _ (h.between d g i),
    fun d => realize (m _) (m _) _ _ (h.finish d)⟩

end Prescribed
end
end WeakUnits.Geometry.Sites
