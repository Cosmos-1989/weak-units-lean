module
public import WeakUnits.ContractionCriterion

@[expose] public section

/-! # From separate two-hole contexts to one simultaneous context -/
namespace WeakUnits.Rewriting
open Orders Line
namespace NamedRegions
variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {S : A.Box → D.Event → Prop} {c : D.Event → Option A.Box}
variable {J : Type}

def select (A : Signature P.Edge) (u : J → A.Box) : Signature P.Edge :=
  ⟨J,fun i => A.input (u i),fun i => A.output (u i),
    fun i => A.positive (u i),fun i => A.coPositive (u i)⟩

def pick (F : Fill A P.sig) (u : J → A.Box) : Fill (select A u) P.sig :=
  ⟨fun i : J => F.insert (u i),fun i : J => F.src (u i),fun i : J => F.dst (u i)⟩

def supports (S : A.Box → D.Event → Prop) (u : J → A.Box) :
    (select A u).Box → D.Event → Prop := fun i : J => S (u i)

theorem complete (h : F.Complete) (u : J → A.Box) :
    (pick F u).Complete := fun i : J => h (u i)

/-- Every injectively named subfamily itself admits a unique context. -/
theorem subfamily (h : F.Complete) {s : Context P A} (p : Realizes S F s)
    (u : J → A.Box) (e : Function.Injective u) :
    ∃ q : Context P (select A u), Realizes (supports S u) (pick F u) q ∧
      ∀ t, Realizes (supports S u) (pick F u) t → t = q := by
  let occ (i) := Classical.choice (occurrences h p i)
  exact unique_of_occurrences (complete h u) (S := supports S u)
    (fun i : J => occ (u i))
    (fun i j n => Realizes.together h p occ (fun t => n (e t)))

def pair (i j : A.Box) (b : Bool) := if b then j else i

theorem pair_inj {i j : A.Box} (h : i ≠ j) : Function.Injective (pair (A := A) i j) := by
  intro a b e
  cases a <;> cases b
  · rfl
  · exact False.elim (h e)
  · exact False.elim (h e.symm)
  rfl

/-- Lemma 2.3. The pairwise hypothesis uses actual two-hole contexts
with the two prescribed filled supports. The choice of a history and
all auxiliary placements may vary with the pair. -/
theorem lemma_2_3 (h : F.Complete) (occ : ∀ i, Occurrence D (F.insert i) (S i)) :
    (∀ i j : A.Box, i ≠ j → let u := pair (A := A) i j
      ∃ t : Context P (select A u), Realizes (supports S u) (pick F u) t) ↔
    ∃ s : Context P A, Realizes S F s ∧ ∀ t, Realizes S F t → t = s := by
  constructor
  · intro k
    apply unique_of_occurrences h occ
    intro i j n
    let u := pair (A := A) i j
    obtain ⟨s,e⟩ := k i j n
    exact Realizes.together (complete h u) e (fun b : Bool => occ (u b))
      (i := false) (j := true) (show (false : Bool) ≠ true by decide)
  rintro ⟨s,e,_⟩ i j n
  obtain ⟨t,p,_⟩ := subfamily h e _ (pair_inj (A := A) n)
  exact ⟨t,p⟩

end NamedRegions
end WeakUnits.Rewriting
