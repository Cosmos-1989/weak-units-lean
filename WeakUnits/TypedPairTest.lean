module
public import WeakUnits.BasedContraction

@[expose] public section

/-! # The two-hole test commutes with injective reindexing of the original supports -/
namespace WeakUnits.Rewriting.PortContexts
open NamedRegions
variable {P : Rules} {A : Signature P.Edge} {G : Incidence P.Edge} {i j : G.Obj}
    {D : Board P} {J : Type} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}
def SideBySide (G : Incidence P.Edge) (i j : G.Obj) (F : Fill A P.sig)
    (S : A.Box → D.Event → Prop) (a b : A.Box) :=
  let u := pair (A := A) a b
  ∃ s : Based G i j (select A u), Realizes (supports S u) (pick F u) s.raw

theorem select_pair (u : J → A.Box) (a b : J) :
    SideBySide G i j (pick F u) (supports S u) a b ↔ SideBySide G i j F S (u a) (u b) := by
  have l : u ∘ pair (A := select A u) a b = pair (A := A) (u a) (u b) := by
    funext t; cases t <;> rfl
  change (∃ s : Based G i j (select A (u ∘ pair (A := select A u) a b)),
    Realizes (supports S (u ∘ pair (A := select A u) a b))
      (pick F (u ∘ pair (A := select A u) a b)) s.raw) ↔ _
  rw [l]
  rfl

theorem pair_test (k : G.Legal P.sig) (w : G.Walk i D.path.src j) (h : F.Complete)
    (u : J → A.Box) (o : ∀ r, Occurrence D (F.insert (u r)) (S (u r))) :
    Solves G i j (supports S u) (pick F u) ↔
      ∀ a b, a ≠ b → SideBySide G i j F S (u a) (u b) := by
  rw [← based_2_3 (S := supports S u) k w (complete h u) o]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => select_pair u _ _

end WeakUnits.Rewriting.PortContexts
