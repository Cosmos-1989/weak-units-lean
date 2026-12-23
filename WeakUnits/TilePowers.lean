module
public import WeakUnits.TileTensorPasting

@[expose] public section

/-! # Associative multiplication of states with a coherent unit -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}

/-- A state acts on all arrows into e. Its unit is equipped with
natural comparison cells whose action is compatible with multiplication. -/
structure Power (D : Domain G) (e : G.Obj) where
  state : State D e
  I : Strip state state
  value : I.cell = state.p
  law : Pasting I I I state.m

namespace Power

def mul (U V : Power D e) : Power D e where
  state := U.state.mul V.state
  I := U.I.tensor V.I
  value := by rw [Strip.tensor_cell,U.value,V.value]; rfl
  law := U.law.tensor V.law

theorem ext {U V : Power D e} (h : U.state = V.state) (k : HEq U.I V.I) : U = V := by
  cases U
  cases V
  cases h
  cases k
  rfl

theorem assoc (U V W : Power D e) : (U.mul V).mul W = U.mul (V.mul W) :=
  ext (U.state.assoc _ _) (U.I.tensor_assoc V.I W.I)

theorem lam_self (U : Power D e) : left U.state.p U.state.m U.I.cell = U.state.m := by
  rw [U.value,U.state.unit.lam_id]

theorem rho_self (U : Power D e) : right U.state.p U.state.m U.I.cell = U.state.m := by
  rw [U.value,U.state.unit.rho_id]

end Power

/-- The multiplication can be any arrow with the prescribed endpoints.
Only existence and uniqueness of lifts will require an equivalence. -/
structure Seed (D : Domain G) where
  p : G.Cell
  m : G.Cell
  op : G.Cell
  marked : D.marked p
  unit : UnitData p m
  face : Face op
  source : G.src op = G.src p ⊛ G.src p
  target : G.tgt op = G.src p

namespace Seed
variable (E : Seed D)

def state : State D (G.src E.p) where
  p := E.p
  m := E.m
  F a := E.p ⊠ a ◇ E.op
  marked := E.marked
  unit := E.unit
  act := by
    constructor
    · exact fun a => (sv _ _).trans (sh _ _)
    · exact fun a => (tv _ _).trans E.target
    · exact fun p => (E.unit.face.link.h p).v E.face.link
    intro a b c d e v w
    rw [E.unit.face.left_h v w,E.face.right_v (E.unit.face.link.h v) (E.unit.face.link.h w)]

def φ := Form.make (G.src E.p) fun a b => E.m ⊠ (a ◇ b) ◇ E.op

theorem phi {s t : G.Cell} (r : Pair (G.src E.p) s t) :
    E.φ.val s t = E.m ⊠ (s ◇ t) ◇ E.op := Form.at_pair _ r

theorem phi_link {s t : G.Cell} (r : Pair (G.src E.p) s t) :
    E.φ.val s t ∶ E.p ⊠ s ◇ E.state.F t ⟹ E.state.F (s ◇ t) := by
  have k := (E.unit.reduce.h (r.fst.v r.snd).link).v E.face.link
  rw [interchange E.unit.loop r.mid,va] at k
  rw [E.phi r]
  exact k
end Seed

end
end WeakUnits.Tiles
