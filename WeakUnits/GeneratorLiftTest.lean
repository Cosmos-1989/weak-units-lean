module
public import WeakUnits.ComputadSpecification
public import WeakUnits.ProjectionTestTheorem

@[expose] public section

/-! # Generator preservation and lifting against arbitrary active operators -/
namespace WeakUnits.Theta.GlobularTest
open Site Collapse
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {y u : D.Obj}
/-- The three extensions use exactly the same admissibility conditions
and the same universal properties as the pasting theorem. -/
structure FreeComputad (r : ThreeColumns w x)
    (d : GlobeFaces R D.pt y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) where
  O : Type
  E : Type
  I : Type
  J : Type
  a : E → Bool → O
  L : SetPre D
  l : NatMap (discrete D O) L
  t : E → L.obj y
  paths : Free d l t a
  b : I → Bool → L.obj y
  pos : Positive d l b
  H : SetPre D
  m : NatMap L H
  s : I → H.obj (w.form (columnRow x 1))
  plane : Free f m s b
  c : J → Bool → H.obj (w.form (columnRow x 1))
  adm : Admissible r f l m c
  T : SetPre D
  k : NatMap H T
  v : J → T.obj u
  space : Free g k v c

variable {r : ThreeColumns w x} {d : GlobeFaces R D.pt y}
    {f : GlobeFaces R y (w.form (columnRow x 1))} {g : GlobeFaces R (w.form (columnRow x 1)) u}

/-- These tests refer to the final nerves. In particular no maps of
the intermediate skeletons and no choices of lifts are supplied. -/
def TakesNames (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T) : Prop :=
  (∀ i, ∃ j, F.app (x := D.pt) (P.k.app (P.m.app (P.l.app i))) =
    Q.k.app (Q.m.app (Q.l.app j))) ∧
  (∀ i, ∃ j, F.app (P.k.app (P.m.app (P.t i))) = Q.k.app (Q.m.app (Q.t j))) ∧
  (∀ i, ∃ j, F.app (P.k.app (P.s i)) = Q.k.app (Q.s j)) ∧
  ∀ i, ∃ j, F.app (P.v i) = Q.v j

def UniqueLifts (r : ThreeColumns w x) (d : GlobeFaces R D.pt y)
    (f : GlobeFaces R y (w.form (columnRow x 1))) (g : GlobeFaces R (w.form (columnRow x 1)) u) : Prop :=
  ∀ (P Q : FreeComputad r d f g) (F : NatMap P.T Q.T), TakesNames P Q F →
    (∀ {a b} (h : D.hom a b), R.active h →
      ∀ (p : P.T.obj a) (q : Q.T.obj b), Q.T.res h q = F.app p →
        ∃ z, (P.T.res h z = p ∧ F.app z = q) ∧
          ∀ z', P.T.res h z' = p → F.app z' = q → z' = z) ∧
    ∀ {a} (p : P.T.obj a), Nondegenerate R P.T p ↔ Nondegenerate R Q.T (F.app p)

end WeakUnits.Theta.GlobularTest
