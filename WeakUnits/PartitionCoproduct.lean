module
public import WeakUnits.PartitionFibres

@[expose] public section

/-! # Descent of simplicial maps along a partition -/
namespace WeakUnits.Pasting
noncomputable section
variable {I B : Type} {E : I → Simp} {Y : B → Simp} {f : I → B}
    {g : ∀ i, Map (E i) (Y (f i))}
namespace Partition
variable (p : Partition f g) {m : Nat} {b : B}

variable {K Z : Simp} {u : ∀ i, Map (E i) K}

abbrev Disjoint (u : ∀ i, Map (E i) K) :=
  Partition (E := E) (Y := fun _ : Unit => K) (fun _ => ()) u

variable (c : Disjoint u)

theorem onto (c : Disjoint u) {m} (x : K.obj m) : ∃ i, ∃ a, (u i).app a = x := by
  obtain ⟨i,a,h⟩ := c.cover (b := ()) x
  exact ⟨i,a,eq_of_heq (Sigma.mk.inj h).2⟩

def join (c : Disjoint u) (v : ∀ i, Map (E i) Z) {m} (x : K.obj m) : Z.obj m :=
  (v (onto c x).choose).app (onto c x).choose_spec.choose

theorem join_eq (c : Disjoint u) (v : ∀ i, Map (E i) Z) {m} (i : I) (x : (E i).obj m) :
    join c v ((u i).app x) = (v i).app x := by
  let a := (u i).app x
  let w := fun t : Σ j, (E j).obj m => (v t.1).app t.2
  suffices h : (⟨(onto c a).choose,(onto c a).choose_spec.choose⟩ : Σ j, (E j).obj m) = ⟨i,x⟩
      from congrArg w h
  have e := (onto c a).choose_spec.choose_spec
  generalize (onto c a).choose_spec.choose = y at *
  generalize (onto c a).choose = j at *
  have t : j = i := c.index (i := j) (j := i) (x := y) (z := x)
    (congrArg (fun z => (⟨(),z⟩ : Σ _ : Unit, K.obj m)) e)
  subst j
  exact congrArg (Sigma.mk i) (c.mono i _ e)

def desc (c : Disjoint u) (v : ∀ i, Map (E i) Z) : Map K Z where
  app := join c v
  natural := by
    intro n m r x
    obtain ⟨i,a,rfl⟩ := onto c x
    rw [← (u i).natural,join_eq,join_eq]
    exact (v i).natural r a

end Partition
end
end WeakUnits.Pasting
