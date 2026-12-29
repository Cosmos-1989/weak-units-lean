module
public import WeakUnits.FullHeightNerves

@[expose] public section

/-! # Relative comparison on the lifted generators and every actual family of top terms -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource
open Indexed Cells.Plane Cells.Plane.Comparison
variable {n : Nat} {N : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}

open Site.PathRestriction (Solves)
open Term (Closed sections)
variable {I : Type} {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)}
    (L : Alphabet N I) (F : Domains (pureNerve N) V Y R)

/-- The component for a closed family adjoins exactly those presentations
to the old skeleton and the generating globes. -/
def regionOf {D : Alphabet.Word N → Prop} (h : Closed D) : Part Y :=
  (F.part L.core).union (F.part (sections h))

structure Comparison (e : Fin 2 → (Site.space (full Y) R).obj 0) : Prop where
  whole : Solves (select R (top (F.part L.core))) e
  family : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Solves (select R ((F.part L.core).left (F.part (sections d))))
      (fun j => (select R (top (regionOf L F d))).app (e j))
  between : ∀ {D G : Alphabet.Word N → Prop} (d : Closed D) (g : Closed G)
    (i : Below (regionOf L F d) (regionOf L F g)),
    Solves (select R i) (fun j => (select R (top (regionOf L F g))).app (e j))
  finish : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Solves (select R (top (regionOf L F d))) e

theorem lift {e : Fin 2 → (Site.space (full (pureNerve N)) V).obj 0}
    (k : InjectiveFibrant R) (c : L.Comparison e)
    (q : Fin 2 → (Site.space (full Y) R).obj 0) (w : ∀ j, F.ends e j = q j) :
    Comparison L F q := by
  rw [← funext w]
  refine ⟨F.finish rfl k e c.whole,?_,?_,?_⟩
  · intro D d
    exact F.solve rfl (F.union _ _) k _ _ e (c.family d)
  · intro D G d g i
    have j : Below (L.core.union (sections d)) (L.core.union (sections g)) := by
      apply F.reflect
      rw [F.union,F.union]
      exact i
    exact F.solve (F.union _ _) (F.union _ _) k j i e (c.between d g j)
  intro D d
  exact F.finish (F.union _ _) k e (c.finish d)

end
end WeakUnits.Theta.Positive.PureSite.Extension
