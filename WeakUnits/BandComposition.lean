module
public import WeakUnits.BandArrows

@[expose] public section

/-! # Top comparison commutes with both products of bands -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Band
variable (E : Free D) {P Q R S T : Band D (G.src E.p)}

theorem top_h (i : Parallel P Q) (j : Parallel R S) :
    top E P Q i ⊠ top E R S j = top E (P.tensor R) (Q.tensor S) (i.tensor j) := by
  cases P
  cases Q
  cases R
  cases S
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  dsimp at a b c d
  cases a
  cases b
  cases c
  cases d
  exact E.top_h _ _ _ _

theorem top_congr (i : Parallel P Q) (j : Parallel R S) (p : P = R) (q : Q = S) :
    top E P Q i = top E R S j := by cases p; cases q; rfl

theorem top_v (i : Parallel P Q) (j : Parallel R S) (k : P.tgt = R.src) :
    top E P Q i ◇ top E R S j = top E (P.seq R) (Q.seq S) (i.seq j k) := by
  have l := i.2.symm.trans (k.trans j.1)
  refine Eq.trans (b := top E (P.splice R k) (Q.splice S l) ⟨i.1,j.2⟩) ?_
    (top_congr E _ _ (join k).symm (join l).symm)
  cases P
  cases Q
  cases R
  cases S
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  dsimp at a b c d k
  cases a
  cases b
  cases c
  cases d
  cases k
  exact E.top_v _ _ _ _
end Band

end
end WeakUnits.Tiles
