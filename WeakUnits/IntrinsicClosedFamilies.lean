module
public import WeakUnits.TowerGeneratorImages
public import WeakUnits.FullPureTheorem

@[expose] public section

/-! # Relative extensions indexed by proper factors in the given source itself -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
open Site.PathRestriction (Solves)
variable {N : System initial.{0} (site n)} {D : Pre (siteCat n)}
    {R : Pre (siteCat 4)} {Y : SetPre (siteCat 4)}
    {q : Fin 2 → (Site.space (full Y) R).obj 0}

variable (T : Part U) (F : Domains U D Y R)

def region {W : Cell U → Prop} (d : Closed W) : Part Y :=
  (F.part T).union (F.part (sections d))

structure Families (q : Fin 2 → (Site.space (full Y) R).obj 0) : Prop where
  whole : Solves (select R (top (F.part T))) q
  family : ∀ {W : Cell U → Prop} (d : Closed W),
    Solves (select R ((F.part T).left (F.part (sections d))))
      (fun j => (select R (top (region T F d))).app (q j))
  between : ∀ {W G : Cell U → Prop} (d : Closed W) (g : Closed G)
    (i : Below (region T F d) (region T F g)),
    Solves (select R i) (fun j => (select R (top (region T F g))).app (q j))
  finish : ∀ {W : Cell U → Prop} (d : Closed W),
    Solves (select R (top (region T F d))) q

variable (M : Alphabet N I) (e : SetIso (pureNerve N) U)
    (k : Extension.image e M.core = T)

include k in
theorem regions_match {W : Cell U → Prop} (d : Closed W) :
    regionOf M ((change e D).seq F) (closed_pull e.to d) = region T F d := by
  change (F.part (Extension.image e M.core)).union
    (F.part (Extension.image e (sections (closed_pull e.to d)))) = _
  rw [k,sections_image]
  rfl

theorem same_parts {L M L' M' : Part Y} (a : L = L') (b : M = M')
    {i : Below L M} {j : Below L' M'}
    (h : Solves (select R i) (fun s => (select R (top M)).app (q s))) :
    Solves (select R j) (fun s => (select R (top M')).app (q s)) := by
  subst L' M'
  exact h

theorem same_source {L M : Part Y} (a : L = M)
    (h : Solves (select R (top L)) q) : Solves (select R (top M)) q := by
  subst M
  exact h

include k in
theorem intrinsic (h : Extension.Comparison M ((change e D).seq F) q) : Families T F q := by
  subst T
  refine ⟨h.whole,?_,?_,?_⟩
  · intro W d
    have t := h.family (closed_pull e.to d)
    exact same_parts (q := q) rfl (regions_match _ F M e rfl d) t
  · intro W G d g i
    have a := regions_match _ F M e rfl d
    have b := regions_match _ F M e rfl g
    have r := h.between (closed_pull e.to d) (closed_pull e.to g) (by rw [a,b]; exact i)
    exact same_parts (q := q) a b r
  intro W d
  have t := h.finish (closed_pull e.to d)
  exact same_source (regions_match _ F M e rfl d) t

end
end WeakUnits.Theta.Indexed.Computads
