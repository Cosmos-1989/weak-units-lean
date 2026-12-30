module
public import WeakUnits.TypedPairTest

@[expose] public section

/-! # Two-hole witnesses are independent of the order of the two names -/
namespace WeakUnits.Rewriting.PortContexts
open NamedRegions
variable {P : Rules} {A : Signature P.Edge} {G : Incidence P.Edge} {i j : G.Obj}
    {D : Board P} {J : Type} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}
theorem swap_holes (k : G.Legal P.sig) (w : G.Walk i D.path.src j) (h : F.Complete)
    {a b : A.Box} (d : SideBySide G i j F S a b) : SideBySide G i j F S b a := by
  let u := pair (A := A) a b
  obtain ⟨s,e⟩ := d
  have m : Solves G i j (supports S u) (pick F u) := by
    rw [solves_iff k w]
    exact ⟨s.raw,e,fun _ v => Realizes.unique (complete h u) v e⟩
  have z := occurrences (complete h u) e
  exact (pair_test k w h u (fun r => Classical.choice (z r))).mp m true false (by decide)

theorem typed_principal (k : G.Legal P.sig) (w : G.Walk i D.path.src j) (h : F.Complete)
    (u : J → A.Box) :
    Solves G i j (supports S u) (pick F u) ↔
      (∀ r, Nonempty (Occurrence D (F.insert (u r)) (S (u r)))) ∧
      ∀ a b, a ≠ b → SideBySide G i j F S (u a) (u b) := by
  constructor
  · intro e
    have o := ((based_2_2 k w (complete h u)).mp e).1
    exact ⟨o,(pair_test k w h u (fun r => Classical.choice (o r))).mp e⟩
  rintro ⟨o,p⟩
  exact (pair_test k w h u (fun r => Classical.choice (o r))).mpr p

end WeakUnits.Rewriting.PortContexts
