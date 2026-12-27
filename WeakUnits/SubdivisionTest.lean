module
public import WeakUnits.GlobularReductions
public import WeakUnits.AmbientSubdivisions
public import WeakUnits.CylinderTest

@[expose] public section

/-! # A nerve-level subdivision test stated solely in terms of the free presentation -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj} {v y u : D.Obj}
/-- All presentations over one principal arrow, with refinement by actual
active maps. Removing the sole globe gives the proper subdivisions. -/
def SubdivisionsAt (G : Collapse.TopGlobe S) (N : SetPre C)
    (z : N.obj G.obj) (basic : Prop) : Prop :=
  ∃ (B : CutMaps.Thin) (Y : B.Obj → C.Obj) (a : ∀ i, N.obj (Y i)),
    Join.FiniteOrder B ∧
    (∀ i, KeepsGenerators S N (a i) ∧ N.res (G.arrow _) (a i) = z) ∧
    (∀ {q} (b : N.obj q), KeepsGenerators S N b → N.res (G.arrow _) b = z →
      ∃ i, Y i = q ∧ HEq (a i) b) ∧
    (∀ i j, Y i = Y j → HEq (a i) (a j) → i = j) ∧
    (∀ i j, B.le i j ↔ ∃ f : C.hom (Y i) (Y j), S.active f ∧ N.res f (a j) = a i) ∧
    (∀ i j (f g : C.hom (Y i) (Y j)), S.active f → S.active g →
      N.res f (a j) = a i → N.res g (a j) = a i → f = g) ∧
    (∃ i, (∀ j, S.globe (Y j) ↔ j = i) ∧ ∀ j, B.le i j) ∧
    let P := Join.sub B (fun i => ¬ S.globe (Y i))
    (Nonempty P.Obj ↔ ¬ basic) ∧
    (¬ basic → Pasting.WeakMap (Pasting.Fillers.terminate (Join.Nerves.simp P)))

def FreeSubdivisions (G : Collapse.TopGlobe R) (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) :=
  ∀ {O E I J : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {b : I → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : I → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ {c : J → Bool → H.obj (w.form (columnRow x 1))},
    Admissible r f l m c → ∀ {T : SetPre D} {k : NatMap H T} {p : J → T.obj u},
    Free g k p c → ∀ z : T.obj G.obj, SubdivisionsAt G T z
      ((∃ o, k.app (m.app (l.app o)) = z) ∨
       (∃ i, T.res (G.arrow _) (k.app (m.app (t i))) = z) ∨
       (∃ i, T.res (G.arrow _) (k.app (s i)) = z) ∨
       (∃ i, T.res (G.arrow _) (p i) = z))

end WeakUnits.Theta.GlobularTest
