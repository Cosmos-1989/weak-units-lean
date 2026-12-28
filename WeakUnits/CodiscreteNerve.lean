module
public import WeakUnits.UniversalPair
public import WeakUnits.StrictLocal
public import WeakUnits.CoskeletalLabels

@[expose] public section

/-! # The strict top extension with precisely one cell for each parallel pair -/

namespace WeakUnits.Theta.UniversalPair
open Site Collapse
noncomputable section
variable {n m : Nat} {N M : SetPre (theta n)} {X Y : Pre (theta (n+1))}

open Theta
theorem strict_coskeleton {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {K : SetPre C} (b : Basis d H) (k : d.StrictBelow K) : StrictSegal S (d.cosk K) := by
  intro z
  let t := d.sk_strict k z
  have e (p : Label (d.sk z) K) :
      sections (d.cosk K) (S.core z) p = d.expand (p.restr t.inc) := rfl
  apply bij_unique
  · intro p q h
    erw [e p,e q] at h
    exact t.one _ _ (b.expand_inj h)
  intro a
  obtain ⟨q,h⟩ := t.onto (b.contract a)
  exact ⟨q,(e q).trans ((congrArg d.expand h).trans (b.expand_contract a))⟩

def codiscrete (N : SetPre (theta n)) :=
  (height (n+1)).cosk (N.pull (Reduction.top n).r)

theorem strict (k : StrictSegal (Support.thetaSystem n) N) :
    StrictSegal (Support.thetaSystem (n+1)) (codiscrete N) :=
  strict_coskeleton (thetaBasis n) (Reduction.strict_nerve k)

def category (s : PresentationByCategory N) : PresentationByCategory (codiscrete N) :=
  .recognize _ (strict s.strict)

def lower (N : SetPre (theta n)) :
    SetIso N ((codiscrete N).pull (Reduction.top n).i) :=
  (Reduction.restricted (Reduction.inclusion n) N).trans
    (SetIso.ofBijective (((height (n+1)).unitAt (N.pull (Reduction.top n).r)).pull (Reduction.top n).i)
      (fun x => ((height (n+1)).unit_bijective (N.pull (Reduction.top n).r) ((thetaBasis n).included x)).1)
      (fun x => ((height (n+1)).unit_bijective (N.pull (Reduction.top n).r) ((thetaBasis n).included x)).2))

def cell (p : TopPair N) : TopPair.Cells (codiscrete N) (lower N) p :=
  ⟨TopPair.label p,fun e => by
    let r := topRim n
    have h : (TopPair.label p).val (r.face e) (r.inSk e) = (TopPair.raise p).side e :=
      congrArg (fun q => ParallelPair.side q e) (r.pair_bound (TopPair.raise p))
    apply Label.ext
    intro x f l
    exact ((TopPair.label p).natural f _ (r.inSk e)).trans
      (congrArg ((N.pull (Reduction.top n).r).res f) h)⟩

theorem unique_cell (p : TopPair N) (q : TopPair.Cells (codiscrete N) (lower N) p) :
    q = cell p := by
  apply Subtype.ext
  apply (topRim n).pair_one (K := N.pull (Reduction.top n).r)
  apply ParallelPair.ext
  intro e
  let f := (topRim n).face e
  let d := height (n+1)
  have h : d.move f q.val = d.move f (cell p).val :=
    (q.property e).trans ((cell p).property e).symm
  have l := d.source ((theta (n+1)).unit _) ((thetaBasis n).included (topGlobe n).obj)
  exact (Label.congr q.val _ _ ((theta _).left f).symm).trans
    ((Label.at_eq h _ l).trans (Label.congr (cell p).val _ _ ((theta _).left f)))

end
end WeakUnits.Theta.UniversalPair
