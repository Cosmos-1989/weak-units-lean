module
public import WeakUnits.UniversalPair

@[expose] public section

/-! # The free pair object and its maps in the category of strict nerves -/

namespace WeakUnits.Theta.UniversalPair
open Site Collapse
noncomputable section
variable {n m : Nat} {N M : SetPre (theta n)} {X Y : Pre (theta (n+1))}

def realization (u : NatMap (skeleton n) N) : TopPair N := (generator n).map u

def prescribe (p : TopPair N) : NatMap (skeleton n) N :=
  (extend (TopPair.raise p)).seq (Reduction.restricted (Reduction.inclusion n) N).inv

theorem realization_prescribe (p : TopPair N) : realization (prescribe p) = p :=
  ParallelPair.ext fun e =>
    (congrArg (Reduction.restricted (Reduction.inclusion n) N).inv.app
      (extend_side (TopPair.raise p) e)).trans
        ((Reduction.restricted (Reduction.inclusion n) N).left (p.side e))

theorem injective : Function.Injective (realization (N := N)) := by
  intro u v e
  let j := Reduction.restricted (Reduction.inclusion n) N
  have h : u.seq j.to = v.seq j.to :=
    determined (K := N.pull (Reduction.top n).r) fun t =>
      congrArg j.to.app (congrArg (fun p => p.side t) e)
  apply NatMap.ext
  intro x t
  exact (j.left (u.app t)).symm.trans ((congrArg (j.inv.app (x := x))
    (congrArg (fun q => NatMap.app q (x := x) t) h)).trans (j.left _))

theorem prescribe_realization (u : NatMap (skeleton n) N) :
    prescribe (realization u) = u := injective (realization_prescribe _)

theorem prescribe_natural (g : NatMap N M) (p : TopPair N) :
    (prescribe p).seq g = prescribe (p.map g) := by
  apply injective
  rw [realization_prescribe]
  exact congrArg (fun t => ParallelPair.map t g) (realization_prescribe p)

theorem free (p : TopPair N) :
    ∃ u : NatMap (skeleton n) N, (∀ e, u.app ((generator n).side e) = p.side e) ∧
      ∀ v : NatMap (skeleton n) N, (∀ e, v.app ((generator n).side e) = p.side e) → v = u :=
  ⟨prescribe p,fun e => congrArg (fun t => t.side e) (realization_prescribe p),fun v h =>
    injective ((ParallelPair.ext (p := realization v) h).trans (realization_prescribe p).symm)⟩

end
end WeakUnits.Theta.UniversalPair
