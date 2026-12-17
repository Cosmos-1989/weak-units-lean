module
public import WeakUnits.MatchingFlags

@[expose] public section

/-! # A comparison using actual prefix and suffix products

The restricted column may have degenerate layers. Testing equality of
its cuts against the prescribed positive string suffices in both directions.
-/
namespace WeakUnits.Cutting.Assembly
open CutMaps Join Words Interval Pasting Theta.Support
variable {C G : Type} {M : Model G C} {K : Book M} {a : C} {B : Thin}
   {S : Allocation B} (U : Assembly K a S) {A : Category C} (H : Attached K A)
   {b c : B.Obj} (p : U.Entries A b) (q : U.Entries A c) (e : B.le b c)
   (f : U.Arrows p q e)

abbrev Raw := ∀ i, Chain A (p i).n

/-- Read the composite through every vertex. Outside the allocated
interval the sample may be chosen arbitrarily. -/
structure Evaluates (r : U.Raw p) : Prop where
  total : ∀ i, (r i).total = U.cell b i
  samples : ∀ i k hk, ∃ t : K.Samples (U.cell c),
    (∀ j u, t j = (q j).pair H _ ((f i j u).bound k hk)) ∧
    (U.piece e i).join t = Chain.split H (total i) k hk

variable {U H p q e f} {r : U.Raw p}

theorem Evaluates.mark (s : U.Evaluates H p q e f r) (i j) (u : S.hit e i j) k hk x :
    (Chain.split H (s.total i) k hk).mark ((U.piece e i).name j u x) =
      ((q j).pair H _ ((f i j u).bound k hk)).mark x := by
  obtain ⟨t,g,d⟩ := s.samples i k hk
  rw [← d]
  exact ((U.piece e i).mark t j u x).trans
    (congrArg (fun z => Book.Pair.mark z x) (g j u))

theorem Evaluates.tracks (s : U.Evaluates H p q e f r) :
    (∀ i, (p i).path = r i) ↔ U.Tracks H p q e f := by
  rw [tracks_iff]
  constructor
  · intro h i j u k hk x
    have z : (p i).pair H k hk = Chain.split H (s.total i) k hk :=
      Book.Pair.ext (congrArg (fun v => Chain.part v 0 k (Nat.zero_le _) hk) (h i))
        (congrArg (fun v => Chain.part v k _ hk (Nat.le_refl _)) (h i))
    rw [z]
    exact s.mark i j u k hk x
  intro h i
  apply Chain.eq_by_marks H (p i).total (s.total i) (p i).pos
  intro k hk
  funext x
  obtain ⟨j,u,y,rfl⟩ := (U.piece e i).full x
  exact (h i j u k hk y).trans (s.mark i j u k hk y).symm

theorem evaluates_of_parts {r : U.Raw p} (t : ∀ i, (r i).total = U.cell b i)
    (parts : ∀ i k l (a : k ≤ l) (d : l ≤ (p i).n) (s : S.J c → C),
      (∀ j u, s j = ((q j).path.res (f i j u)).part k l a d) →
        (r i).part k l a d = U.part e i s)
    (h : U.Active p q e f) : U.Evaluates H p q e f r := by
  classical
  refine ⟨t,?_⟩
  intro i k hk
  let v : K.Samples (U.cell c) := fun j =>
    if u : S.hit e i j then (q j).pair H _ ((f i j u).bound k hk)
    else (K.empty _).choose
  have g (j u) : v j = (q j).pair H _ ((f i j u).bound k hk) := by simp [v,u]
  refine ⟨v,g,Book.Pair.ext ?_ ?_⟩
  · symm
    apply parts
    intro j u
    rw [Book.first,g j u]
    exact ((q j).path.congr (h i j u).1 rfl).symm
  symm
  apply parts
  intro j u
  rw [Book.last,g j u]
  exact ((q j).path.congr rfl (h i j u).2).symm

end WeakUnits.Cutting.Assembly
