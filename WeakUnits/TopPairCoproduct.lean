module
public import WeakUnits.TopPairStrata

@[expose] public section

/-! # The universal property of the top-globe sum before taking components -/

namespace WeakUnits.Theta.TopPair
open Site Collapse Pasting
noncomputable section
variable {n k m : Nat} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

variable {L : Simp} (f : ∀ p : TopPair N, Map (stratum a p) L)

def glue (f : ∀ p : TopPair N, Map (stratum a p) L) : Map (total a) L where
  app t := (f (tag a t)).app (sectionAt a t)
  natural u t := (f (tag a t)).natural u (sectionAt a t)

theorem read_glue (p : TopPair N) (t : (stratum a p).obj k) (s : (total a).obj k)
    (h : (includeAt a p).app t = s) : (glue a f).app s = (f p).app t := by
  have l := separate a t (sectionAt a s) (h.trans (cover a s).symm)
  subst p
  exact congrArg (f _).app (include_one a _ k ((cover a s).trans h.symm))

theorem glue_include (p : TopPair N) : (includeAt a p).thenMap (glue a f) = f p :=
  Map.ext fun t => read_glue a f p t _ rfl

theorem universal (f : ∀ p : TopPair N, Map (stratum a p) L) :
    ∃ g : Map (total a) L, (∀ p, (includeAt a p).thenMap g = f p) ∧
      ∀ g', (∀ p, (includeAt a p).thenMap g' = f p) → g' = g :=
  ⟨glue a f,glue_include a f,fun _ e => detect a fun p => (e p).trans (glue_include a f p).symm⟩

variable (g : NatMap N M) (v : Transform T U)
    (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)

def onStratum (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)
    (p : TopPair N) : Map (stratum a p) (stratum b (p.map g)) where
  app := fun {k} t => ⟨(v.val _).app t.val,fun j => by
    have u := congrArg (fun q : Transform N.const (U.pull (Reduction.top n).i) =>
      (q.val _).app (m := 0) (p.side j)) e
    refine (v.natural _ t.val).symm.trans ((congrArg (v.val _).app (t.property j)).trans ?_)
    rw [labelled_side,labelled_side]
    exact ((v.val _).natural (Arrow.drop k) _).trans
      (congrArg (fun z => (U.obj _).constant z k) u)⟩
  natural := fun r t => Subtype.ext ((v.val _).natural r t.val)

theorem inclusion_natural (e : a.thenMap (v.pull (Reduction.top n).i) = g.const.thenMap b)
    (p : TopPair N) :
    (includeAt a p).thenMap ((assignedChange g v e).val _) =
      (onStratum a b g v e p).thenMap (includeAt b (p.map g)) :=
  Map.ext fun _ => Pair.ext rfl (label_natural g p).symm

end
end WeakUnits.Theta.TopPair
