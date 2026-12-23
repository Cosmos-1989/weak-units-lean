module
public import WeakUnits.TileCorners

@[expose] public section

/-! # Descent from split inputs along a local unit -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

namespace Domain
def idAt (D : Domain G) (x : G.Obj) : G.Cell := (D.existsAt x).choose
def multAt (D : Domain G) (x : G.Obj) : G.Cell := (D.existsAt x).choose_spec.choose

theorem unitAt (D : Domain G) (x : G.Obj) :
    UnitData (D.idAt x) (D.multAt x) :=
  ⟨D.regular (D.existsAt x).choose_spec.choose_spec.2.1,(D.existsAt x).choose_spec.choose_spec.2.2⟩
theorem srcAt (D : Domain G) (x : G.Obj) : G.src (D.idAt x) = x :=
  (D.existsAt x).choose_spec.choose_spec.1
theorem tgtAt (D : Domain G) (x : G.Obj) : G.tgt (D.idAt x) = x :=
  (D.unitAt x).loop.trans (D.srcAt x)
end Domain

variable {U V W M N L : Power D e}

namespace Balanced
variable (P : Balanced U V) (Q : Balanced V W)

def glue : Form e :=
  Form.make e fun s t =>
    let d := left (D.idAt (G.src s)) (D.multAt (G.src s)) s
    (W.state.input (P.both Q) d t)⁻ ≫
      P.step Q (D.idAt (G.src s)) s t ≫ U.state.output d t

abbrev carried (s t : G.Cell) := (P.glue Q).val s t

theorem descent (r : Pair e s t) (h : G.src s = x) :
    let p := D.idAt x
    let d := left p (D.multAt x) s
    (P.carried Q s t ∶ W.state.input (P.both Q) s t ⟹ U.state.output s t) ∧
      W.state.input (P.both Q) d t ≫ P.carried Q s t =
        P.step Q p s t ≫ U.state.output d t := by
  subst x
  let z := G.src s
  have u := D.unitAt z
  have l := u.lam r.fst (D.srcAt z).symm
  have a := W.state.in_link (P.both_face Q) l r.snd.link
  have b := (P.typed Q u.face (D.tgtAt z) r).seq (U.state.out_link l r.snd.link)
  dsimp only [carried,glue]
  rw [Form.at_pair _ r]
  exact ⟨a.symm.seq b,(a.assoc a.symm b).symm.trans
    ((congrArg (fun w => w ≫ _) a.undo).trans b.left)⟩

theorem glue_link (r : Pair e s t) :
    P.carried Q s t ∶ W.state.input (P.both Q) s t ⟹ U.state.output s t :=
  (P.descent Q r rfl).1

end Balanced

end
end WeakUnits.Tiles
