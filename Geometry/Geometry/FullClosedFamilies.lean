module
public import Geometry.RelativePaths
public import WeakUnits.FullPureTheorem
public import WeakUnits.FullChangeTheorem

@[expose] public section

/-! # Geometric extensions on the full pure site for arbitrary closed families -/

namespace WeakUnits.Geometry
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open RelativePaths (Result realize_solutions)
namespace FullComparison

variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    (L : Alphabet N I) (F : Domains (pureNerve N) V Y R)

structure Realized (e : Fin 2 → (Theta.Site.space (full Y) R).obj 0) : Prop where
  whole : Result (select R (top (F.part L.core))) e
  family : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Result (select R ((F.part L.core).left (F.part (sections d))))
      (fun j => (select R (top (regionOf L F d))).app (e j))
  between : ∀ {D G : Alphabet.Word N → Prop} (d : Closed D) (g : Closed G)
    (i : Below (regionOf L F d) (regionOf L F g)),
    Result (select R i) (fun j => (select R (top (regionOf L F g))).app (e j))
  finish : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Result (select R (top (regionOf L F d))) e


theorem closed {L : Alphabet N I} {F : Domains (pureNerve N) V Y R}
    {e : Fin 2 → (Theta.Site.space (full Y) R).obj 0}
    (w : Extension.Comparison L F e) : Realized L F e :=
  ⟨realize_solutions w.whole,fun d => realize_solutions (w.family d),
    fun d f i => realize_solutions (w.between d f i),fun d => realize_solutions (w.finish d)⟩

end FullComparison
end
end WeakUnits.Geometry
