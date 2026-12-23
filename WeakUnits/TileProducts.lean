module
public import WeakUnits.TileCoherence

@[expose] public section

/-! # Associativity and tensor compatibility of unit constraints -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {p q : G.Cell}
namespace UnitData
variable (u₀ : UnitData p m)
include u₀

theorem lam_id : left p m p = m := by
  have t := u₀.lam u₀.face rfl
  have h := u₀.lam_nat t (sv _ _)
  rw [u₀.lam_mul u₀.face u₀.face rfl] at h
  have r := u₀.reduce.v u₀.face.link
  rw [va] at r
  have z := t.v u₀.face.link
  rw [va] at z
  apply (u₀.right t.dom u₀.face ((tv p p).trans u₀.loop) u₀.loop (sv p p)).cancel t u₀.reduce
  apply t.cancel_right z r
  rw [(u₀.left_lift u₀.face rfl).2] at h
  exact h.symm

theorem rho_id : right p m p = m := by
  apply u₀.rho_unique u₀.loop u₀.reduce
  have k := (u₀.left_lift u₀.face rfl).2
  rw [u₀.lam_id] at k
  exact k.symm

theorem assoc : m ◇ p = p ◇ m := by
  have k := (u₀.left_lift u₀.face rfl).2
  rw [u₀.lam_id] at k
  exact k.symm

variable (v₀ : UnitData q n) (reg : Regular (p ⊠ q))
include v₀ reg

theorem prod : UnitData (p ⊠ q) (m ⊠ n) := by
  refine ⟨reg,?_⟩
  have t := u₀.reduce.h v₀.reduce
  rwa [interchange u₀.loop v₀.loop] at t

theorem lam_h (s : Face a) (t : Face b) (i : G.src a = G.src p) (j : G.src b = G.src q) :
    left (p ⊠ q) (m ⊠ n) (a ⊠ b) = left p m a ⊠ left q n b := by
  have l := u₀.lam s i
  have r := v₀.lam t j
  apply (u₀.prod v₀ reg).lam_unique (by rw [sh,sh,i,j])
  · have z := l.h r
    rwa [interchange (u₀.loop.trans i.symm) (v₀.loop.trans j.symm)] at z
  have z : G.tgt p = G.src (left p m a) := u₀.loop.trans (l.start.trans (sv p a)).symm
  have w : G.tgt q = G.src (left q n b) := v₀.loop.trans (r.start.trans (sv q b)).symm
  rw [← interchange z w,(u₀.left_lift s i).2,(v₀.left_lift t j).2]
  exact interchange (u₀.reduce.finish.trans ((tv p p).trans (u₀.loop.trans i.symm)))
    (v₀.reduce.finish.trans ((tv q q).trans (v₀.loop.trans j.symm)))

theorem rho_h (s : Face a) (t : Face b) (i : G.tgt a = G.src p) (j : G.tgt b = G.src q) :
    right (p ⊠ q) (m ⊠ n) (a ⊠ b) = right p m a ⊠ right q n b := by
  have l := u₀.rho s i
  have r := v₀.rho t j
  apply (u₀.prod v₀ reg).rho_unique (by rw [th,sh,i,j])
  · have z := l.h r
    rwa [interchange i j] at z
  have z := l.finish.trans ((tv a p).trans u₀.loop)
  have w := r.finish.trans ((tv b q).trans v₀.loop)
  rw [← interchange z w,(u₀.right_lift s i).2,(v₀.right_lift t j).2]
  exact interchange (i.trans (u₀.reduce.start.trans (sv p p)).symm)
    (j.trans (v₀.reduce.start.trans (sv q q)).symm)

end UnitData

end
end WeakUnits.Tiles
