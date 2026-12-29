module
public import WeakUnits.FullPureTheorem

@[expose] public section

/-! # Relative path comparison using just the images of the subpresheaves -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
open Cells Cells.Native Cells.Native.Diagram
open Term (Closed sections)
variable {n : Nat} {N : System initial.{0} (site n)} {I : Type}
    {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)} {V : Pre (siteCat n)}

structure OnImages (L : Alphabet N I) (H : Part (pureNerve N) → Part Y)
    (e : Fin 2 → (Site.space (full Y) R).obj 0) : Prop where
  whole : Solves (select R (top (H L.core))) e
  family : ∀ {D : Alphabet.Word N → Prop} (d : Closed D)
    (i : Below (H L.core) (H (L.core.union (sections d)))),
    Solves (select R i) (fun j => (select R (top (H (L.core.union (sections d))))).app (e j))
  between : ∀ {D G : Alphabet.Word N → Prop} (d : Closed D) (g : Closed G)
    (i : Below (H (L.core.union (sections d))) (H (L.core.union (sections g)))),
    Solves (select R i) (fun j => (select R (top (H (L.core.union (sections g))))).app (e j))
  finish : ∀ {D : Alphabet.Word N → Prop} (d : Closed D),
    Solves (select R (top (H (L.core.union (sections d))))) e

theorem Comparison.images {L : Alphabet N I} {F : Domains (pureNerve N) V Y R}
    {e : Fin 2 → (Site.space (full Y) R).obj 0} (c : Comparison L F e) :
    OnImages L F.part e := by
  refine ⟨c.whole,?_,?_,?_⟩
  · intro D d
    rw [F.union]
    exact fun _ => c.family d
  · intro D G d g
    rw [F.union,F.union]
    exact fun i => c.between d g i
  intro D d
  rw [F.union]
  exact c.finish d

end
end WeakUnits.Theta.Positive.PureSite.Extension
