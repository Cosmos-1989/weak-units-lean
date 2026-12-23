module
public import WeakUnits.MatchingSpread

@[expose] public section

/-! # Agreement is detected at a single pair of units -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


namespace Balanced
variable {P P' : Balanced U V} {Q Q' : Balanced V W}

theorem pre_iff (z : f ∶ P.strip.cell ⟹ P'.strip.cell)
    (hs : Face s) (i : G.tgt s = G.src t) (r : Pair e t q)
    (d : Agrees P.strip P'.strip f t q) :
    Agrees P.strip P'.strip f (s ◇ t) q := by
  have l := U.state.unit.lam_nat z P.strip.start
  have k : left U.state.p U.state.m P.strip.cell ≫ f =
      U.I.cell ◇ f ≫ left U.state.p U.state.m P'.strip.cell := by rw [U.value]; exact l.symm
  exact (Match.paste_iff P.pre P'.pre U.I.face.link z z k hs i r d).mpr
    ((Match.id U.I).test (r.last hs i))

theorem post_iff (z : f ∶ P.strip.cell ⟹ P'.strip.cell) (hs : Face s)
    (i : G.tgt s = G.src t) (r : Pair e t q)
    (d : Agrees P.strip P'.strip f (s ◇ t) q) :
    Agrees P.strip P'.strip f s (t ◇ q) := by
  have l := V.state.unit.rho_nat z P.strip.finish
  have k : right V.state.p V.state.m P.strip.cell ≫ f =
      f ◇ V.I.cell ≫ right V.state.p V.state.m P'.strip.cell := by rw [V.value]; exact l.symm
  exact (Match.paste_iff P.post P'.post z V.I.face.link z k hs i r ((Match.id _).test r)).mp d

theorem unit_test {p : G.Cell} (u : UnitData p m) (v : G.src p = e)
    (z : f ∶ P.strip.cell ⟹ P'.strip.cell) (k : Agrees P.strip P'.strip f p p) :
    Match P.strip P'.strip f := by
  have b : Pair e p p := ⟨u.face,u.face,u.loop,u.loop.trans v⟩
  have h {t : G.Cell} (r : Face t) (l : G.tgt t = e) :
      Agrees P.strip P'.strip f t p := by
    have i := l.trans v.symm
    exact Match.transport z (b.first r) (u.rho r i) u.face.link (pre_iff z r i b k)
  refine ⟨z,?_⟩
  intro s t r
  have i := r.endAt.trans v.symm
  have c : Pair e t p := ⟨r.snd,u.face,i,b.endAt⟩
  exact Match.transport z (c.last r.fst r.mid) r.fst.link (u.rho r.snd i)
    (post_iff z r.fst r.mid c (h (r.fst.v r.snd) ((tv _ _).trans r.endAt)))

theorem match_seq (k : Match P.strip P'.strip f) (l : Match Q.strip Q'.strip g) :
    Match (P.seq Q).strip (P'.seq Q').strip (f ◇ g) := by
  have z := k.edge.v l.edge
  refine ⟨z,?_⟩
  intro s t r
  have u := D.unitAt (G.src s)
  have c := (Match.paste_iff (P.pasted Q) (P'.pasted Q') k.edge l.edge z
    (z.left.trans z.right.symm) u.face (D.tgtAt _) r (l.test r)).mpr
    (k.test (r.last u.face (D.tgtAt _)))
  exact Match.transport (P := P.join Q) (P' := P'.join Q') z (r.first u.face)
    (u.lam r.fst (D.srcAt _).symm) r.snd.link c

end Balanced

end
end WeakUnits.Tiles
