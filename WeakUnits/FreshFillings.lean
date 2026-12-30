module
public import WeakUnits.ManyObjectContexts
public import WeakUnits.ContextSpecification

@[expose] public section

/-! # Independence under both exchange of context steps and exchange inside fresh fillers -/
namespace WeakUnits.Rewriting.PortContexts
open NamedRegions
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj} {v : Path P}
    {p : List E} {name : E → P.Box} {F : Fill A P.sig}
    {S : A.Box → E → Prop} {s : Path (slots P A).rules}
/-- Both old boxes and holes may be interpreted by arbitrary parallel
histories over a new signature with the same edge types. -/
def Stable (G : Incidence P.Edge) (i j : G.Obj) (v : Path P)
    (s : Path (slots P A).rules) :=
  ∀ l r : History (slots P A).rules, Exchange s.steps l → Exchange s.steps r →
    ∀ (B : Signature P.Edge), G.Legal B → ∀ H K : Fill (slots P A) B,
      (∀ b, Exchange (H.insert b).steps (K.insert b).steps) →
        Run (P := B.rules) v.src (H.expand l) v.dst ∧ Typed (P := B.rules) G i j (H.expand l) ∧
        Run (P := B.rules) v.src (K.expand r) v.dst ∧ Typed (P := B.rules) G i j (K.expand r) ∧
        Exchange (H.expand l) (K.expand r)

theorem expansion {L M : Signature E} {H K : Fill L M}
    (h : ∀ b, Exchange (H.insert b).steps (K.insert b).steps) (l : History L.rules) :
    Exchange (H.expand l) (K.expand l) := by
  induction l with
  | nil => exact .refl _
  | cons s _ ih => exact ((h s.rule).whisker s.left s.right).append ih

theorem stable (w : G.Walk i v.src j) (t : Witness v p name F S s) :
    Stable G i j v s := by
  intro l r a b B k H K e
  have h := a.preserves.mp s.runs
  have u := b.preserves.mp s.runs
  rw [← t.2.1,← t.output]
  have g : G.Walk i s.src j := t.2.1.symm ▸ w
  exact ⟨H.run h,(check k.sides (H.run h) g).2,K.run u,(check k.sides (K.run u) g).2,
    (H.maps (a.symm.trans b) h).trans (expansion e r)⟩

end WeakUnits.Rewriting.PortContexts
