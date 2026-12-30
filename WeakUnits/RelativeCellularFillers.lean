module
public import WeakUnits.ParameterLayers

@[expose] public section

/-! # Prescribed parameter values throughout a cellular extension -/
namespace WeakUnits.Theta.Cellular
open Site
noncomputable section
variable {C : Cat} {I : Type} {P : Shapes C I} {K L T V : SetPre C}
    {A : Part K} {B : Part L} {R : Layers A P} {Q : Layers B P}
/-- The chosen extension must lie over its index whenever the
boundary already lies over that index. -/
structure Relative (P : Shapes C I) (v : NatMap T V) where
  use : Fillers (P.over V) T
  fixed : ∀ i (a : Label ((P.over V).rim i) T),
    (∀ {x} (s : (P.obj i.1).obj x) k, v.app (a.val s k) = i.2.app s) →
      (use.extend i a).seq v = i.2

variable {v : NatMap T V} {a : Label A T} {b : NatMap K V}
    {U : Relative P v}

theorem Assigned.base {x} {s : K.obj x} {r : T.obj x}
    (h : Assigned (R.over b) U.use a s r)
    (e : ∀ {y} (t : K.obj y) k, v.app (a.val t k) = b.app t) :
    v.app r = b.app s := by
  induction h with
  | old t k => exact e _ k
  | @place i p k c _ x s _ ih =>
    have eq (y) (t : (P.obj i.1).obj y) : b.app (p.app t) = i.2.app t :=
      congrArg (fun q => NatMap.app q t) k.2
    have l := U.fixed i c (fun t u => (ih t u).trans (eq _ t))
    exact (congrArg (fun q => NatMap.app q s) l).trans (eq _ s).symm

namespace Relative

def solve (U : Relative P v) (R : Layers A P) (a : Label A T) (b : NatMap K V) : NatMap K T :=
  (R.over b).extend U.use a

theorem boundary (U : Relative P v) (R : Layers A P) (a : Label A T) (b : NatMap K V)
    {x} (s : K.obj x) (k : A.has s) : (U.solve R a b).app s = a.val s k :=
  (R.over b).boundary U.use a s k

theorem projects (U : Relative P v) (R : Layers A P)
    (e : ∀ {y} (t : K.obj y) k, v.app (a.val t k) = b.app t) :
    (U.solve R a b).seq v = b :=
  NatMap.ext fun t => ((R.over b).specified U.use a t).base e

theorem natural (U : Relative P v) {c : Label B T} {d : NatMap L V} {f : NatMap K L}
    (h : Maps R Q f) (e : f.seq d = b)
    (k : ∀ {x} (s : K.obj x) l, a.val s l = c.val (f.app s) (h.old _ l)) :
    U.solve R a b = f.seq (U.solve Q c d) :=
  (h.over e).extend (U := U.use) (W := U.use) (g := ⟨id,fun _ _ => rfl⟩)
    (a := a) (b := c) (fun _ _ => rfl) k
end Relative

end
end WeakUnits.Theta.Cellular
