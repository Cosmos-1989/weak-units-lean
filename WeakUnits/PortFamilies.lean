module
public import WeakUnits.PortWitnesses

@[expose] public section

/-! # Contraction and two-hole contexts from raw port witnesses -/

namespace WeakUnits.Rewriting
namespace PortContexts

variable {P : Rules} {A : Signature P.Edge} {E : Type}

open Orders NamedRegions

variable {D : Board P} {F : Fill A P.sig} {S : A.Box → D.Event → Prop}
    {s : Path (slots P A).rules}

open NamedRegions

def Singles (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∀ i : A.Box, let u := fun _ : Unit => i
    ∃ t, Witness v p name (pick F u) (fun j => S (u j)) t

def Pairs (v : Path P) (p : List E) (name : E → P.Box) (F : Fill A P.sig)
    (S : A.Box → E → Prop) :=
  ∀ i j : A.Box, i ≠ j → let u := pair (A := A) i j
    ∃ t, Witness v p name (pick F u) (fun b => S (u b)) t

theorem node_eq (S : A.Box → D.Event → Prop) (x : D.Event) :
    node (mark S) x = owner S x := by
  unfold node owner Panel.owner
  split <;> split <;> simp_all

theorem arc_eq (S : A.Box → D.Event → Prop) :
    Arc D.order D.steps (mark S) = Contracted S := by
  funext i j
  simp only [Arc,Contracted,node_eq]

theorem separated_iff :
    Separated (A := A) D.order D.steps S ↔
      Disjoint S ∧ ∀ i, ¬ Relation.TransGen (Contracted S) i i := by
  constructor
  · rintro ⟨d,c,t,h⟩
    have e := Names.unique (S := S) (c := c) t
    subst c
    rw [arc_eq] at h
    exact ⟨d,h⟩
  rintro ⟨d,h⟩
  rw [← arc_eq] at h
  exact ⟨fun _ _ _ a b => d a b,mark S,d.names,h⟩

theorem singles_iff (h : F.Complete) :
    Singles D.path D.order (label D) F S ↔
      ∀ i, Nonempty (Occurrence D (F.insert i) (S i)) := by
  constructor
  · intro w i
    let u : Unit → A.Box := fun _ => i
    obtain ⟨q,k⟩ := (exists_iff (F := pick F u) (S := supports S u)).mp (w i)
    exact occurrences (complete h u) k ()
  intro w i
  let u : Unit → A.Box := fun _ => i
  have occ (j : Unit) : Occurrence D ((pick F u).insert j) (supports S u j) :=
    Classical.choice (w i)
  letI : Subsingleton (select A u).Box := inferInstanceAs (Subsingleton Unit)
  obtain ⟨q,k,_⟩ := single (complete h u) (S := supports S u) occ
  exact exists_iff.mpr ⟨q,k⟩

theorem pairs_iff (h : F.Complete) (a : Singles D.path D.order (label D) F S) :
    Pairs D.path D.order (label D) F S ↔ Unique D.path D.order (label D) F S := by
  rw [unique_iff h,← lemma_2_3 h (fun i => Classical.choice ((singles_iff h).mp a i))]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => exists_iff

end PortContexts
end WeakUnits.Rewriting
