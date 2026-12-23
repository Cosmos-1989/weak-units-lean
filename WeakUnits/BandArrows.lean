module
public import WeakUnits.TileBands

@[expose] public section

/-! # Top comparison over bands with common endpoints -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Band
def Parallel (P Q : Band D e) := P.src = Q.src ∧ P.tgt = Q.tgt
variable {P Q R S T : Band D e}

theorem refl (P : Band D e) : Parallel P P := ⟨rfl,rfl⟩
theorem Parallel.trans (p : Parallel P Q) (q : Parallel Q R) : Parallel P R :=
  ⟨p.1.trans q.1,p.2.trans q.2⟩

theorem Parallel.tensor (p : Parallel P Q) (q : Parallel R S) :
    Parallel (P.tensor R) (Q.tensor S) :=
  ⟨by change P.src.mul R.src = Q.src.mul S.src; rw [p.1,q.1],
   by change P.tgt.mul R.tgt = Q.tgt.mul S.tgt; rw [p.2,q.2]⟩

theorem Parallel.seq (p : Parallel P Q) (q : Parallel R S) (i : P.tgt = R.src) :
    Parallel (P.seq R) (Q.seq S) := by
  have j := p.2.symm.trans (i.trans q.1)
  exact ⟨(seq_src i).trans (p.1.trans (seq_src j).symm),(seq_tgt i).trans (q.2.trans (seq_tgt j).symm)⟩
end Band

namespace Band
variable (E : Free D) {P Q R S T : Band D (G.src E.p)}

def top (E : Free D) (P Q : Band D (G.src E.p)) (h : Parallel P Q) : G.Cell := by
  cases P with | mk x y p =>
  cases Q with | mk z w q =>
  have i := h.1
  have j := h.2
  dsimp at i j
  cases i
  cases j
  exact E.top p q

theorem link (h : Parallel P Q) : top E P Q h ∶ P.cell ⟹ Q.cell := by
  cases P
  cases Q
  obtain ⟨i,j⟩ := h
  dsimp at i j
  cases i
  cases j
  exact E.top_link _ _

theorem top_id (P : Band D (G.src E.p)) : top E P P (refl _) = P.cell := by
  cases P
  exact E.top_id _

theorem top_seq (i : Parallel P Q) (j : Parallel Q R) :
    top E P Q i ≫ top E Q R j = top E P R (i.trans j) := by
  cases P
  cases Q
  cases R
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  dsimp at a b c d
  cases a
  cases b
  cases c
  cases d
  exact E.top_seq _ _ _

theorem loop (P : Band D (G.src E.p)) (i : P.src = P.tgt) : D.marked P.cell := by
  cases P
  dsimp at i
  cases i
  exact E.loop E.marks _
end Band

end
end WeakUnits.Tiles
