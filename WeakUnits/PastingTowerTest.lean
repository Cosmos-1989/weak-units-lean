module
public import WeakUnits.ThreeColumns
public import WeakUnits.PastingFreeModels

@[expose] public section

/-! # The three free attachments with arbitrary lower nerves -/
namespace WeakUnits.Theta.GlobularTest
open Site
variable {C D : Cat} {S : Support C} {R : Support D}
    {w : Coordinates S R} {x : C.Obj}
    {v y u : D.Obj} {L H : SetPre D} {I : Type}
/-- The two cells agree on both codimension-one faces. -/
def Parallel (d : GlobeFaces R y u) (p : I → Bool → H.obj u) :=
  ∀ i e, H.res (d.face e) (p i false) = H.res (d.face e) (p i true)

/-- A two-generator has two nonidentity parallel one-cells as sides. -/
def Positive (d : GlobeFaces R y u) (l : NatMap L H) (p : I → Bool → H.obj u) :=
  Parallel d p ∧ ∀ i e, ¬ ∃ a, l.app a = p i e

/-- A three-generator has two parallel, full two-cells as sides. -/
def Admissible (r : ThreeColumns w x)
    (d : GlobeFaces R y (w.form (columnRow x 1))) {O : SetPre D}
    (l : NatMap O L) (m : NatMap L H) (p : I → Bool → H.obj (w.form (columnRow x 1))) :=
  Parallel d p ∧ ∀ i e, r.Full l m (p i e)

/-- Perform the three free attachments. At each step the lower
skeleton can be *any* model of the preceding universal properties. -/
structure Tower (r : ThreeColumns w x)
    (d : GlobeFaces R v y) (f : GlobeFaces R y (w.form (columnRow x 1)))
    (g : GlobeFaces R (w.form (columnRow x 1)) u) : Prop where
  first : ∀ (O E : Type) (a : E → Bool → O), Attaches (L := discrete D O) d a
  second : ∀ {O E : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ (B : Type) (b : B → Bool → L.obj y), Positive d l b → Attaches f b
  third : ∀ {O E : Type} {a : E → Bool → O}
    {L : SetPre D} {l : NatMap (discrete D O) L} {t : E → L.obj y}, Free d l t a →
    ∀ {B : Type} {b : B → Bool → L.obj y}, Positive d l b →
    ∀ {H : SetPre D} {m : NatMap L H} {s : B → H.obj (w.form (columnRow x 1))},
    Free f m s b → ∀ (J : Type) (c : J → Bool → H.obj (w.form (columnRow x 1))),
      Admissible r f l m c → Attaches g c

end WeakUnits.Theta.GlobularTest
