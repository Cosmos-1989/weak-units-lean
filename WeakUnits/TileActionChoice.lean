module
public import WeakUnits.TileActionPowers

@[expose] public section

/-! # The coherent comparison between any parallel expressions -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


namespace Free
variable (E : Free D) {R S : Action D (G.src E.p)}
  (P Q : Balanced R.power S.power)

theorem detects : P.Detects Q E.p := by
  obtain ⟨_,i⟩ := E.reducible S
  have h := P.strip.start.trans Q.strip.start.symm
  have l := P.strip.finish.trans Q.strip.finish.symm
  refine (E.full P.strip.face Q.strip.face h l).combine (fun k => k.h E.unit.face.link)
    (i.fully (P.strip.face.h E.unit.face) (Q.strip.face.h E.unit.face) ?_ ?_ ?_)
  · rw [th,P.strip.finish,E.unit.loop,S.power.state.act.start]
  · rw [th,Q.strip.finish,E.unit.loop,S.power.state.act.start]
  rw [sh,sh,h]

theorem compare : Balanced.Comparison P Q :=
  Balanced.compare E.unit rfl (E.detects P Q)

def top := (E.compare P Q).arrow

theorem top_link : E.top P Q ∶ P.strip.cell ⟹ Q.strip.cell :=
  (E.compare P Q).match_arrow.edge
theorem top_id : E.top P P = P.strip.cell := (E.compare P P).one

theorem top_seq (T : Balanced R.power S.power) :
    E.top P Q ≫ E.top Q T = E.top P T := (E.compare P Q).seq (E.compare Q T) (E.compare P T)

variable {J K : Action D (G.src E.p)}
theorem top_v (L M : Balanced S.power J.power) :
    E.top P Q ◇ E.top L M = E.top (R := R) (S := J) (P.seq L) (Q.seq M) :=
  (E.compare P Q).vertical (E.compare L M) (E.compare (P.seq L) (Q.seq M))

theorem top_h (L M : Balanced J.power K.power) :
    E.top P Q ⊠ E.top L M = E.top (R := R.mul J) (S := S.mul K) (P.tensor L) (Q.tensor M) :=
  (E.compare P Q).horizontal (E.compare L M)
    (E.compare (R := R.mul J) (S := S.mul K) (P.tensor L) (Q.tensor M))

theorem loop (h : Marked D) (T : Balanced R.power R.power) :
    D.marked T.strip.cell := by
  let I := Balanced.identity R.power
  have t : D.marked I.strip.cell := by
    change D.marked R.power.I.cell
    rw [R.power.value]
    exact R.power.state.marked
  exact h.change (E.top_link I T) t
end Free

end
end WeakUnits.Tiles
