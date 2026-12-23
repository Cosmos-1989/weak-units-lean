module
public import WeakUnits.TileCancellation

@[expose] public section

/-! # Cancellable tensor actions on all positive powers -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

/-- In addition to the power record we retain the preservation of
equivalences on each input of the associated action. -/
structure Action (D : Domain G) (e : G.Obj) where
  power : Power D e
  keep : ∀ {s}, Equiv D s → G.tgt s = e → Equiv D (power.state.F s)

namespace Action
variable (R S T : Action D e)

def mul : Action D e where
  power := R.power.mul S.power
  keep l i := R.keep (S.keep l i) (S.power.state.act.finish _)

theorem ext (h : R.power = S.power) : R = S := by
  cases R
  cases S
  cases h
  rfl

theorem assoc : (R.mul S).mul T = R.mul (S.mul T) :=
  ext _ _ (Power.assoc _ _ _)

abbrev cell := R.power.state.p
abbrev obj := G.src R.cell

theorem mul_obj : (R.mul S).obj = R.obj ⊛ S.obj := sh _ _
end Action

structure Free (D : Domain G) extends Seed D where
  marks : Marked D
  equiv : Equiv D op
  full : ∀ {a b}, Face a → Face b → G.src a = G.src b → G.tgt a = G.tgt b →
    Fully (fun f => f ⊠ p) a b
  onto : ∀ (x y : G.Obj) {t}, Face t → G.src t = x ⊛ G.src p → G.tgt t = y ⊛ G.src p →
    ∃ a, Face a ∧ G.src a = x ∧ G.tgt a = y ∧ ∃ f, f ∶ a ⊠ p ⟹ t

namespace Free
variable (E : Free D)

def first : Action D (G.src E.p) where
  power := E.toSeed.power
  keep := by
    intro s u w
    apply ((Equiv.of_mark E.marks E.marked).tensor u).seq E.equiv E.marks
    rw [th,E.unit.loop,w,E.source]

variable (R S : Action D (G.src E.p))

theorem reducible : Equiv D (R.power.state.F E.p) :=
  R.keep (Equiv.of_mark E.marks E.marked) E.unit.loop

def choose : Balanced R.power S.power := by
  let V := S.power.state
  let U := R.power.state
  have d : Nonempty (Balanced R.power S.power) := by
    obtain ⟨_,i⟩ := E.reducible S
    obtain ⟨a,d,x,y,k,l⟩ := i.lift E.marks (U.act.face _ E.unit.face)
      ((U.act.finish _).trans (V.act.finish _).symm)
    obtain ⟨b,t,w,h,f,g⟩ := E.onto R.obj S.obj d (x.trans (U.act.start _)) (y.trans (V.act.start _))
    exact ⟨fromSample E.unit rfl t w h ((g.v i.fwd.link).seq l)⟩
  exact Classical.choice d
end Free

end
end WeakUnits.Tiles
