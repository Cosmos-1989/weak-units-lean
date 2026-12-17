module
public import WeakUnits.FixedBoundary

@[expose] public section

/-! # Segal descent with the lower-dimensional data fixed

The proof lifts a labelling on the lower skeleton first. It then glues
the resulting data to the specified labelling on the core and lifts on
the remaining supports. The lifting parameter is an arbitrary monomorphism.
-/
namespace WeakUnits.Theta.Basis
open Site
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {z : C.Obj} {X Y : Pre C} {K : SetPre C} (b : Basis d H)
include b

theorem fixed_exact (a : Transform Y X) {A : Part (yo z)}
    (l : Exact Y (A.inter (d.sk z)) (d.sk z))
    (r : Exact X (A.union (d.sk z)) (full _)) :
    Exact (d.fixed a) A (full _) := by
  refine ⟨top _,?_⟩
  intro P U V i p q e
  let p₁ := p.post ((d.forget a).power V)
  let p₂ := p.post ((d.skeleton a).power V)
  let q₁ := q.post ((d.forget a).power U)
  let q₂ := q.post ((d.skeleton a).power U)
  obtain ⟨t,g,k⟩ := l.choose_spec i (b.extract p₂) (b.lowerAll q₂) (b.compare e)
  have same : p₁.restr (A.fst (d.sk z)) = (t.post (a.power V)).restr (A.snd (d.sk z)) :=
    (b.coherence p).trans (congrArg (fun v => Label.post v (a.power V)) g.symm)
  obtain ⟨w,j,m⟩ := p₁.glue (t.post (a.power V)) fun f h u => Label.at_eq same f ⟨h,u⟩
  have compat : w.post (test X i) = q₁.restr (top _) := by
    apply Label.union_ext
    · exact (congrArg (fun v => Label.post v (test X i)) j).trans
        (congrArg (fun v => Label.post v ((d.forget a).power U)) e)
    exact (congrArg (fun v => Label.post v (test X i)) m).trans
      ((congrArg (fun v => Label.post v (a.power U)) k).trans (b.coherence_all q).symm)
  obtain ⟨x,f,h⟩ := r.choose_spec i w q₁ compat
  have matchSk : x.restr (top (d.sk z)) = t.post (a.power V) :=
    (congrArg (fun v => Label.restr v (A.right (d.sk z))) f).trans m
  have square : x.post ((d.unit X).power V) = (d.whole t).post ((d.map a).power V) :=
    (d.whole_unit x).symm.trans (congrArg d.whole matchSk)
  refine ⟨pullback.pack x (d.whole t) square,pullback.distinguish ?_ ?_,
    pullback.distinguish h ?_⟩
  · exact (congrArg (fun v => Label.restr v (A.left (d.sk z))) f).trans j
  · exact (congrArg d.inflate g).trans (b.inflate_extract p₂)
  exact (congrArg d.whole k).trans (b.whole_lowerAll q₂)

theorem fixed_segal (a : Transform Y X)
    (fx : Cylinders X) (sx : S.Segal X) (fy : Cylinders Y) (sy : S.Segal Y) :
    S.Segal (d.fixed a) :=
  fun z => b.fixed_exact a (d.sk_exact fy sy z) (d.enlarged_exact fx sx z)

theorem fixed_discrete (a : Transform K.const X) (k : d.StrictBelow K)
    (fx : Cylinders X) (sx : S.Segal X) : S.Segal (d.fixed a) :=
  fun z => b.fixed_exact a (d.sk_strict k z).exact_const (d.enlarged_exact fx sx z)

end WeakUnits.Theta.Basis
