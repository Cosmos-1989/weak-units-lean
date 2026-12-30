module
public import WeakUnits.IndexedCoproducts
public import WeakUnits.EndKan
public import WeakUnits.NerveShape

@[expose] public section

/-! # Weak equivalence over a discrete base tested one summand at a time -/
namespace WeakUnits.Pasting.Families
open Fillers (terminate)
variable {I : Type} {E F : I → Simp}

def mapsOut (E : I → Simp) (K : Simp) :
    SimpIso (functions (sum E) K) (pi fun i => functions (E i) K) where
  to :=
    { app := fun t i => ⟨fun q => t.app (⟨i,q.1⟩,q.2),fun u q => t.natural u (⟨i,q.1⟩,q.2)⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨fun q => (t q.1.1).app (q.1.2,q.2),
        fun u q => (t q.1.1).natural u (q.1.2,q.2)⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

theorem sum_test (f : ∀ i, Map (E i) (F i)) (k : ∀ i, KanTest (f i)) :
    KanTest (add f) := by
  intro K u
  have e : HEquiv (map (fun i => Functions.pre (f i) K)) :=
    equiv (fun i => k i u) (fun _ => Functions.object u) (fun _ => Functions.object u)
  exact (HEquiv.of_iso (mapsOut F K)).comp (e.comp (HEquiv.of_iso (mapsOut E K).symm))

def tag (E : I → Simp) : Map (sum E) (discrete I) :=
  ⟨fun t => t.1,fun _ _ => rfl⟩

def points (I : Type) : SimpIso (sum (fun _ : I => discrete Unit)) (discrete I) :=
  ⟨tag _,⟨fun t => ⟨t,()⟩,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem tag_test (k : ∀ i, KanTest (terminate (E i))) : KanTest (tag E) :=
  KanTest.comp (sum_test (fun i => terminate (E i)) k) (KanTest.of_equiv (HEquiv.of_iso (points I)))

end WeakUnits.Pasting.Families
