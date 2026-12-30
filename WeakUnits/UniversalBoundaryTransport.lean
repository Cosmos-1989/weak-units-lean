module
public import WeakUnits.FixedBoundaryUniversal

@[expose] public section

/-! # Transport and uniqueness of a prescribed boundary under a strict isomorphism -/
namespace WeakUnits.Theta
open Site
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {X Y Z K : Pre C} {F G : Pre D}
namespace FixedBy
variable {i : Fun D C} {a : Transform F (X.pull i)} {p : Transform K X}
    {q : Transform (K.pull i) F} (h : FixedBy i a p q)
include h

theorem joint {v w : Transform Z K} (u : v.thenMap p = w.thenMap p)
    (l : (v.pull i).thenMap q = (w.pull i).thenMap q) : v = w := by
  have t : (w.thenMap p).pull i = ((w.pull i).thenMap q).thenMap a :=
    congrArg (w.pull i).thenMap h.square
  obtain ⟨_,_,_,e⟩ := h.maps _ _ t
  exact (e _ u l).trans (e w rfl rfl).symm

theorem adjust (j : Transform G F) (r : Transform F G)
    (l : j.thenMap r = .id G) (k : r.thenMap j = .id F)
    {c : Transform G (X.pull i)} (e : j.thenMap a = c) :
    FixedBy i c p (q.thenMap r) := by
  subst c
  have t : (q.thenMap r).thenMap (j.thenMap a) = q.thenMap a :=
    congrArg (fun y => (q.thenMap y).thenMap a) k
  refine ⟨h.square.trans t.symm,?_⟩
  intro W u v s
  obtain ⟨b,f,g,-⟩ := h.maps u (v.thenMap j) s
  have m : (b.pull i).thenMap (q.thenMap r) = v :=
    (congrArg (fun y => Transform.thenMap y r) g).trans (congrArg v.thenMap l)
  refine ⟨b,f,m,?_⟩
  intro d x y
  apply h.joint (x.trans f.symm)
  exact (congrArg (fun a => ((d.pull i).thenMap q).thenMap a) k).symm.trans
    ((congrArg (fun a => Transform.thenMap a j) y).trans g.symm)

end FixedBy

namespace Basis

variable (b : Basis d H) (j : FullyFaithful H.i) {N : SetPre D}
    (a : Transform N.const (X.pull H.i))

def prescribed : Transform ((d.fixed (H.extend a)).pull H.i) N.const :=
  (b.evaluate (d.skeleton (H.extend a))).thenMap (Reduction.restricted j N).inv.const

theorem fixedBy : FixedBy H.i a (d.forget (H.extend a)) (b.prescribed j a) := by
  let e := Reduction.restricted j N
  exact (b.universal (H.extend a)).adjust e.to.const e.inv.const
    (Transform.ext fun _ _ t => e.left t) (Transform.ext fun _ _ t => e.right t)
    (H.restrict_extend a)

end Basis

end
end WeakUnits.Theta
