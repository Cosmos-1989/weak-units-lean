module
public import WeakUnits.BranchCounting

@[expose] public section

/-! # Every internal wire boundary of a unary band gives a unique seam -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}
    (D : Widths U)

open Band

structure FullBand (D : Widths U) (x : Tile G) : Prop where
  width : D.len x.src = D.len x.tgt
  split : ∀ k, 0 < k → k < D.len x.src →
    ∃ a b, H a b x ∧ D.len a.src = k ∧ D.len a.tgt = k

namespace FullBand
variable {D : Widths U}

theorem across (p : H x y z) (l : FullBand D x) (r : FullBand D y) : FullBand D z := by
  obtain ⟨s,t⟩ := p.horizontal
  constructor
  · rw [D.add s,D.add t,l.width,r.width]
  intro k hk lk
  rw [D.add s] at lk
  rcases Nat.lt_trichotomy k (D.len x.src) with q|q|q
  · obtain ⟨a,b,f,u,v⟩ := l.split _ hk q
    obtain ⟨c,_,g⟩ := h_assoc f p
    exact ⟨a,c,g,u,v⟩
  · exact ⟨x,y,p,q.symm,l.width.symm.trans q.symm⟩
  obtain ⟨a,b,f,u,v⟩ := r.split (k - D.len x.src) (by omega) (by omega)
  obtain ⟨c,g,h⟩ := h_reverse f p
  exact ⟨c,b,h,by rw [D.add g.horizontal.1,u]; omega,
    by rw [D.add g.horizontal.2,v,← l.width]; omega⟩

theorem down (p : Vt x y z) (l : FullBand D x) (r : FullBand D y) : FullBand D z := by
  obtain ⟨s,e,t⟩ := p.vertical
  constructor
  · rw [s,t,l.width,e,r.width]
  intro k hk lk
  rw [s] at lk
  obtain ⟨a,b,f,u,v⟩ := l.split _ hk lk
  rw [l.width,e] at lk
  obtain ⟨c,d,g,w,q⟩ := r.split _ hk lk
  have j := D.cut (e ▸ f.horizontal.2 : H a.tgt b.tgt y.src) g.horizontal.1 (v.trans w.symm)
  obtain ⟨m,n,i,_,h⟩ := square_back f g p j.1 j.2
  exact ⟨m,n,h,by rw [i.vertical.1,u],by rw [i.vertical.2.2,q]⟩

theorem of_number (h : number D x = 0) : FullBand D x := by
  revert h
  refine Tile.induction (F := fun x => number D x = 0 → FullBand D x) ?_ ?_ ?_ x
  · intro w g h
    obtain ⟨s,t⟩ := (no_branch D g).mp h
    exact ⟨s.trans t.symm,fun k u v => by omega⟩
  · intro a b c p l r h
    rw [number_add D p] at h
    exact across p (l (by omega)) (r (by omega))
  intro a b c p l r h
  rw [number_add D p] at h
  exact down p (l (by omega)) (r (by omega))

open Panel

theorem through_right (h : Seamless z) (p : Vt x y z) (l : FullBand D x) : Seamless y := by
  intro a b g
  obtain ⟨c,d,f,_,q⟩ := l.split _ (D.pos a.src)
    (by rw [l.width,p.vertical.2.1]; exact D.short_left g.horizontal.1)
  have r := D.cut (p.vertical.2.1 ▸ f.horizontal.2 : H c.tgt d.tgt y.src) g.horizontal.1 q
  obtain ⟨_,_,_,_,v⟩ := square_back f g p r.1 r.2
  exact h v

theorem through_left (h : Seamless z) (p : Vt x y z) (r : FullBand D y) : Seamless x := by
  intro a b f
  obtain ⟨c,d,g,q,_⟩ := r.split _ (D.pos a.tgt)
    (by rw [← p.vertical.2.1]; exact D.short_left f.horizontal.2)
  have i := D.cut (p.vertical.2.1 ▸ f.horizontal.2 : H a.tgt b.tgt y.src) g.horizontal.1 q.symm
  obtain ⟨_,_,_,_,v⟩ := square_back f g p i.1 i.2
  exact h v

theorem one (h : Seamless x) (r : FullBand D x) : unary D x := by
  have l : D.len x.src = 1 := by
    apply Classical.byContradiction
    intro e
    have t := D.pos x.src
    obtain ⟨_,_,f,_⟩ := r.split 1 (by decide) (by omega)
    exact h f
  exact ⟨l,r.width.symm.trans l⟩

end FullBand

end
end WeakUnits.Cells.Plane
