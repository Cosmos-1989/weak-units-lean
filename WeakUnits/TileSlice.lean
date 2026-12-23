module
public import WeakUnits.UniqueMatching

@[expose] public section

/-! # Evaluation in the last argument at a unit -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


structure Slice (U : Power D e) (a b : G.Cell) where
  val : G.Cell → G.Cell
  face : Face a
  base : Face b
  start : G.src a = G.src U.state.p
  link : ∀ {t}, Face t → G.tgt t = e → val t ∶ a ⊠ t ◇ b ⟹ U.state.F t
  natural : ∀ {t q g}, G.tgt t = e → g ∶ t ⟹ q → a ⊠ g ◇ b ≫ val q = val t ≫ U.state.F g
  action : ∀ {s t}, Pair e s t →
    left U.state.p U.state.m a ⊠ (s ◇ t) ◇ b ≫ val (s ◇ t) =
      U.state.p ⊠ s ◇ val t ≫ U.I.atPair s t

variable {p : G.Cell} (u₀ : UnitData p m) (v₀ : G.src p = e)

namespace Power
variable (U : Power D e)

def eval (U : Power D e) (p m s : G.Cell) : G.Cell :=
  U.I.atPair s p ≫ U.state.F (right p m s)

include u₀ v₀

theorem eval_link (h : Face s) (i : G.tgt s = e) :
    U.eval p m s ∶ U.state.p ⊠ s ◇ U.state.F p ⟹ U.state.F s := by
  have k : Pair e s p := ⟨h,u₀.face,i.trans v₀.symm,u₀.loop.trans v₀⟩
  rw [← U.value]
  exact (U.I.at_link k).seq (U.state.act.map (u₀.rho h k.mid))

theorem eval_nat (l : G.tgt s = e) (k : f ∶ s ⟹ t) :
    U.state.p ⊠ f ◇ U.state.F p ≫ U.eval p m t = U.eval p m s ≫ U.state.F f := by
  have d : Pair e s p := ⟨k.dom,u₀.face,l.trans v₀.symm,u₀.loop.trans v₀⟩
  have r := d.byIso k u₀.face.link
  have u := u₀.rho k.dom d.mid
  have v := u₀.rho k.cod r.mid
  have a := (U.I.face.link.h k).v (U.state.act.map u₀.face.link)
  have w := k.v u₀.face.link
  unfold eval
  rw [← U.value,← a.assoc (U.I.at_link r) (U.state.act.map v),U.I.nat d k u₀.face.link,
    (U.I.at_link d).assoc (U.state.act.map w) (U.state.act.map v),← U.state.act.seq w v,
    u₀.rho_nat k d.mid,U.state.act.seq u k,(U.I.at_link d).assoc (U.state.act.map u) (U.state.act.map k)]

theorem eval_law (r : Pair e s t) :
    U.state.m ⊠ (s ◇ t) ◇ U.state.F p ≫ U.eval p m (s ◇ t) =
      U.state.p ⊠ s ◇ U.eval p m t ≫ U.I.atPair s t := by
  have k : Pair e t p := ⟨r.snd,u₀.face,r.endAt.trans v₀.symm,u₀.loop.trans v₀⟩
  have d := k.first r.fst
  have y := k.last r.fst r.mid
  have z := u₀.rho r.snd k.mid
  have a := U.I.face.h r.fst
  have b := U.state.act.map z
  have v := (U.law.edge.h d.fst.link).v (U.state.act.face _ d.snd).link
  have w := U.state.act.map (u₀.rho d.fst d.mid)
  have l := U.state.act.map (r.fst.link.v z)
  unfold eval
  rw [← v.assoc (U.I.at_link d) w,U.law.square r.fst r.mid k,u₀.rho_mul r.fst r.snd k.mid,
    ← U.value,a.left_v (U.I.at_link k) b,(a.link.v (U.I.at_link k)).assoc (a.link.v b)
      (U.I.at_link r),U.I.nat y r.fst.link z,
    (a.link.v (U.I.at_link k)).assoc (U.I.at_link y) l]

end Power

end
end WeakUnits.Tiles
