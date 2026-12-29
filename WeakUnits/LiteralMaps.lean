module
public import WeakUnits.LiteralFaces
public import WeakUnits.TopPairCoproduct

@[expose] public section

/-! # The induced map on the middle nerve acts by the given functor below the top dimension -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))
   (b : Transform M.const (U.pull (Reduction.top n).i))
   (c : Transform L.const (V.pull (Reduction.top n).i))


variable (g : NatMap N M) (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)

def map (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b) :
    NatMap (nerve a) (nerve b) :=
  move (table a) (table b) (assignedChange g v e).pi

theorem map_lower (x : (theta n).Obj) (t : N.obj x) :
    forget b x ((map a b g v e).app (keep a x t)) = g.app t := by
  have w := congrArg (fun r : NatMap N ((assigned b).pi.pull (Reduction.top n).i) => r.app t)
    (assigned_natural g v e).2.2
  exact (map_at _ _ (below a x) (below b x) _ t).trans
    ((congrArg (assignedLower b).inv.app w).trans ((assignedLower b).left _))

theorem assemble_map (p : TopPair N) (d : (TopPair.stratum a p).components) :
    (assignedChange g v e).pi.app (assemble a ⟨p,d⟩) =
      assemble b ⟨p.map g,(TopPair.onStratum a b g v e p).components d⟩ := by
  change (assignedChange g v e).pi.app (TopPair.realize a p d).val =
    (TopPair.realize b (p.map g) _).val
  rw [← TopPair.class_value,← TopPair.class_value]
  exact Quotient.inductionOn d fun t =>
    congrArg (TopPair.total b).cls (congrArg (fun j : Pasting.Map (TopPair.stratum a p)
      (TopPair.total b) => j.app t) (TopPair.inclusion_natural a b g v e p))

end
end WeakUnits.Theta.Literal
