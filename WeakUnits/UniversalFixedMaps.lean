module
public import WeakUnits.UniversalFixedTheorem

@[expose] public section

/-! # Naturality of the prescribed pullback and its strict quotient -/
namespace WeakUnits.Theta.BoundaryTest
open Site
noncomputable section
variable {C D : Cat} {i : Fun C D}
    {F G : Pre C} {X Y H K : Pre D}
    {a : Transform F (X.pull i)} {b : Transform G (Y.pull i)}
    {p : Transform H X} {q : Transform (H.pull i) F}
    {r : Transform K Y} {s : Transform (K.pull i) G}
/-- On a commuting square the projections determine the map of
pullbacks uniquely, and the quotient determines its strict image. -/
theorem natural (h : FixedBy i a p q) (k : FixedBy i b r s)
    (f : Transform F G) (g : Transform X Y) (e : a.thenMap (g.pull i) = f.thenMap b) :
    ∃ (u : Transform H K) (v : NatMap H.pi K.pi),
      u.thenMap r = p.thenMap g ∧ (u.pull i).thenMap s = q.thenMap f ∧
      (∀ x n (z : (H.obj x).obj n),
        v.app ((H.obj x).quotient.app z) = (K.obj x).quotient.app ((u.val x).app z)) ∧
      ∀ (t : Transform H K) (w : NatMap H.pi K.pi),
        t.thenMap r = p.thenMap g → (t.pull i).thenMap s = q.thenMap f →
        (∀ x n (z : (H.obj x).obj n),
          w.app ((H.obj x).quotient.app z) = (K.obj x).quotient.app ((t.val x).app z)) →
        t = u ∧ w = v := by
  have d : (p.thenMap g).pull i = (q.thenMap f).thenMap b :=
    (congrArg (fun l => l.thenMap (g.pull i)) h.square).trans (congrArg q.thenMap e)
  obtain ⟨u,hu,hv,j⟩ := k.maps _ _ d
  refine ⟨u,u.pi,hu,hv,fun x _ z => ((u.val x).quotient_natural z).symm,?_⟩
  intro t w l m n
  have jt := j t l m
  subst t
  refine ⟨rfl,NatMap.ext ?_⟩
  intro x c
  obtain ⟨z,hz⟩ := (H.obj x).quotient_onto 0 c
  exact (congrArg (fun d => w.app (x := x) d) hz.symm).trans
    ((n x 0 z).trans (((u.val x).quotient_natural z).trans
      (congrArg (u.val x).components hz)))

end
end WeakUnits.Theta.BoundaryTest
