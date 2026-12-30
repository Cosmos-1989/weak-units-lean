module
public import WeakUnits.FreshFillings

@[expose] public section

/-! # A single typed context is valid under all interpretations over the edge set -/
namespace WeakUnits.Rewriting.PortContexts
open NamedRegions
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj} {v : Path P}
    {p : List E} {name : E → P.Box} {F : Fill A P.sig}
    {S : A.Box → E → Prop} {s : Path (slots P A).rules}
def Coherent (G : Incidence P.Edge) (i j : G.Obj) (v : Path P)
    (p : List E) (name : E → P.Box) (F : Fill A P.sig) (S : A.Box → E → Prop) :=
  ∃ s, Witness v p name F S s ∧ G.Legal A ∧
    (∀ t, Witness v p name F S t → Exchange s.steps t.steps) ∧
    (∀ l, Exchange s.steps l → Typed (P := (slots P A).rules) G i j l) ∧ Stable G i j v s

theorem coherent_iff (k : G.Legal P.sig) (w : G.Walk i v.src j) :
    Coherent G i j v p name F S ↔ Unique v p name F S := by
  constructor
  · rintro ⟨s,t,_,h,_⟩
    exact ⟨s,t,fun r e => (h r e).symm⟩
  rintro ⟨s,t,h⟩
  obtain ⟨_,_,_,_,a,_,u⟩ := legal_context k w t
  exact ⟨s,t,a,fun r e => (h r e).symm,fun l e => (u l e).1,stable w t⟩

/-- The original family and every injective reindexing give the
same substitution test. No order on the names is required. -/
def Family (G : Incidence P.Edge) (i j : G.Obj) (v : Path P)
    (p : List E) (name : E → P.Box) (F : Fill A P.sig) (S : A.Box → E → Prop) :=
  ∀ (J : Type) (u : J → A.Box), Function.Injective u →
    Coherent G i j v p name (pick F u) (fun j => S (u j))

theorem self (h : Family G i j v p name F S) : Coherent G i j v p name F S :=
  h A.Box id (fun _ _ f => f)

end WeakUnits.Rewriting.PortContexts
