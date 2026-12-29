module
public import WeakUnits.LiteralFunctor
public import WeakUnits.LiteralQuotient
public import WeakUnits.AssignedFibrancy

@[expose] public section

/-! # Fixed-boundary comparison with equality on every object of the lower skeleton -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
open Collapse
variable {n : Nat} {N M L : SetPre (theta n)} {T U V : Pre (theta (n+1))}
   (a : Transform N.const (T.pull (Reduction.top n).i))
   (b : Transform M.const (U.pull (Reduction.top n).i))
   (c : Transform L.const (V.pull (Reduction.top n).i))


theorem natural (g : NatMap N M) (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b) :
    (assignedChange g v e).thenMap (quotient b) =
        (quotient a).thenMap (map a b g v e).const ∧
    (assignedChange g v e).thenMap (assignedMap b) = (assignedMap a).thenMap v := by
  refine ⟨Transform.ext ?_,(assigned_natural g v e).2.1⟩
  intro x m t
  have h := congrArg (fun f : Transform (assigned a) (assigned b).pi.const =>
    (f.val x).app t) (assigned_natural g v e).1
  exact (congrArg (table b x).write h).trans (congrArg (fun y =>
    (table b x).write ((assignedChange g v e).pi.app y)) ((table a x).restore (((assigned a).toPi.val x).app t)).symm)

theorem lemma_6_1 (s : PresentationByCategory N)
    (f : SegalFibrant (Support.thetaSystem (n+1)) T) (k : (topRim n).ZeroFibres T) :
    SegalFibrant (Support.thetaSystem (n+1)) (assigned a) ∧
    Nonempty (PresentationByCategory (nerve a)) ∧
    (nerve a).pull (Reduction.top n).i = N ∧
    (nerve a).obj (topGlobe (n+1)).obj = (Σ p : TopPair N,
      ((topRim n).fibre T (TopPair.labelled p a)).components) ∧
    (∀ p d j, forget a (topGlobe n).obj
       ((nerve a).res ((topRim n).face j) (pack a ⟨p,d⟩)) = p.side j) ∧
    (∀ x, Pasting.TrivialFibration ((quotient a).val x)) ∧
    ∀ p t, ((quotient a).val _).app ((TopPair.includeAt a p).app t) =
      pack a ⟨p,(TopPair.stratum a p).cls t⟩ :=
  ⟨Basis.assigned_fibrant a s.strict f,⟨.recognize _ (strict a s f k)⟩,
    restriction a,topCells a,face a,fun x {_ _ _} u => trivial a s f k x u,quotient_top a⟩

end
end WeakUnits.Theta.Literal
