module
public import WeakUnits.IntrinsicClosedFamilies

@[expose] public section

/-! # The strict projections give the same fixed endpoints in either presentation -/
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

variable {C : Fin 2 → Four.{0}} (v : View n) (e : Identification P Q)
    (l : ∀ j, NatMap (v.nerve (C j)) (D.level 0)) (a : ∀ j, StrictMap Q (C j))

abbrev precompose (e : Identification P Q) (a : ∀ j, StrictMap Q (C j)) :=
  fun j => e.hom.seq (a j)

theorem endpoint (j) :
    (change (e.nerve v) D).total.to.app
      (strictEnds v (Z := D) l (precompose e a) j) = strictEnds v (Z := D) l a j := by
  apply Domains.to_total
  intro x s _
  change (l j).app ((v.map (e.hom.seq (a j))).app ((v.map e.inv).app s)) =
    (l j).app ((v.map (a j)).app s)
  rw [v.mul,← v.mul e.inv e.hom,e.backward,v.one]

theorem composite_end (F : Domains (v.nerve Q) D Y R) (j)
    (t : (Site.space (full Y) R).obj 0)
    (h : F.total.to.app (strictEnds v (Z := D) l a j) = t) :
    ((change (e.nerve v) D).seq F).ends
      (strictEnds v (Z := D) l (precompose e a)) j = t := by
  unfold Domains.ends
  rw [Domains.total_seq]
  exact (congrArg F.total.to.app (endpoint v e l a j)).trans h

theorem via_model (M : Alphabet N I) (w : SetIso (pureNerve N) U)
    (F : Domains U D Y R) (T : Part U) (k : Extension.image w M.core = T)
    (r : InjectiveFibrant R)
    {p : Fin 2 → (Site.space (full (pureNerve N)) D).obj 0} (h : M.Comparison p)
    (c : ∀ j, ((change w D).seq F).ends p j = q j) : Families T F q :=
  intrinsic T F M w k (Extension.lift M _ r h q c)

end
end WeakUnits.Theta.Indexed.Computads
