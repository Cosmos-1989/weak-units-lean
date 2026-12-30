module
public import WeakUnits.ExtensionRuleTest

@[expose] public section

/-! # Naturality on all computads for arbitrary relative parameters -/
namespace WeakUnits.Theta.GlobularTest
open Site Collapse
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {y u : D.Obj}
    {r : ThreeColumns w x} {d : GlobeFaces R D.pt y}
    {f : GlobeFaces R y (w.form (columnRow x 1))} {g : GlobeFaces R (w.form (columnRow x 1)) u}
    {K L : SetPre D}
structure Rules (P : FreeComputad r d f g) (v : NatMap K L) where
  first : Rule P.l P.t v
  second : Rule P.m P.s v
  third : Rule P.k P.v v

def Compatible (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T)
    (p : NatMap P.L Q.L) (q : NatMap P.H Q.H) : Prop :=
  (∀ {a} (t : P.L.obj a), q.app (P.m.app t) = Q.m.app (p.app t)) ∧
  (∀ {a} (t : P.H.obj a), F.app (P.k.app t) = Q.k.app (q.app t))

/-- Choose extensions simultaneously for every computad. Their
naturality is required only from the test on the final generators.
There is no prior choice of maps of the smaller free stages. -/
def Simultaneous (r : ThreeColumns w x) (d : GlobeFaces R D.pt y)
    (f : GlobeFaces R y (w.form (columnRow x 1))) (g : GlobeFaces R (w.form (columnRow x 1)) u) :
    Prop :=
  ∀ T, Local R T → ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (j : Pasting.Below U V),
    ∃ E : ∀ P : FreeComputad r d f g, Rules P (test T j),
    ∀ (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T), TakesNames P Q F →
      (E P).third.Natural (E Q).third F ∧
      ∃ p q, Compatible P Q F p q ∧ (E P).first.Natural (E Q).first p ∧
        (E P).second.Natural (E Q).second q ∧
        ∀ p' q', Compatible P Q F p' q' → p' = p ∧ q' = q

end WeakUnits.Theta.GlobularTest
