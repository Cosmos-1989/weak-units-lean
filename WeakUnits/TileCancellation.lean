module
public import WeakUnits.TileInverses

@[expose] public section

/-! # Cancellation and lifting after a weak equivalence -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


namespace Inverse
variable (h : Inverse D a b)
include h

theorem cancel (u : Face s) (v : Face t) (x : G.tgt s = G.src a) (y : G.tgt t = G.src a)
    (w : G.src s = G.src t) : Faithful (fun f => f ◇ a) s t := by
  intro f g p q r
  apply ((D.regular h.unit).right u v (x.trans (sv _ _).symm)
    (y.trans (sv _ _).symm) w).cancel p q
  dsimp only at r ⊢
  rw [← va,← va g,r]

theorem fully (u : Face s) (v : Face t) (x : G.tgt s = G.src a) (y : G.tgt t = G.src a)
    (w : G.src s = G.src t) : Fully (fun f => f ◇ a) s t := by
  refine ⟨?_,h.cancel u v x y w⟩
  intro f l
  have p := l.v h.bwd.link
  dsimp only at p
  rw [va s,va t] at p
  obtain ⟨g,k,z⟩ := ((D.regular h.unit).right u v (x.trans (sv _ _).symm)
    (y.trans (sv _ _).symm) w).onto p
  refine ⟨g,k,?_⟩
  apply h.symm.cancel l.dom l.cod ((tv _ _).trans h.src.symm) ((tv _ _).trans h.src.symm)
    (by rw [sv,sv,w]) (k.v h.fwd.link) l
  dsimp only at z ⊢
  rw [va,z]

theorem lift (w : Marked D) (u : Face t) (x : G.tgt t = G.tgt a) :
    ∃ s, Face s ∧ G.src s = G.src t ∧ G.tgt s = G.src a ∧ ∃ f, f ∶ s ◇ a ⟹ t := by
  obtain ⟨m,z⟩ := w.mul h.counit
  have k := z.rho u (x.trans (h.src.symm.trans (sv _ _).symm))
  rw [← va] at k
  exact ⟨t ◇ b,u.v h.bwd,sv _ _,(tv _ _).trans h.tgt,_,k⟩
end Inverse

theorem Fully.combine {F H : G.Cell → G.Cell} (d : ∀ {f}, f ∶ a ⟹ b → F f ∶ F a ⟹ F b) (x : Fully F a b)
    (y : Fully H (F a) (F b)) : Fully (fun f => H (F f)) a b := by
  refine ⟨?_,?_⟩
  · intro f r
    obtain ⟨s,i,k⟩ := y.onto r
    obtain ⟨t,j,l⟩ := x.onto i
    exact ⟨t,j,(congrArg H l).trans k⟩
  intro f g i j l
  exact x.cancel i j (y.cancel (d i) (d j) l)

end
end WeakUnits.Tiles
