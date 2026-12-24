module
public import WeakUnits.BoundaryChanges

@[expose] public section

/-! # Connectivity of the incidence graph is equivalent to horizontal indecomposability -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ports
open Wiring.Address
variable {G : U.Ends → Type} {l r m s n : Forest} {i j k : Nat}
    {α β γ : Name} {x y z : Tile G} {u v w : Tile (Tagged G)} {D : Widths U}
    {χ : Name → Prop}

namespace Flow

open Panel

theorem follows (h : Flow D u l m) : Follows D u l m := by
  refine induction (F := Follows D) ?_ (fun p l r a b => across p l r a b) ?_ h
  · intro w g l m p χ k e b
    obtain ⟨t,z,q⟩ := b
    have g : k-1 < l.length := by omega
    exact (q (e (at_letter.mpr
      ⟨p.touches.mpr (.inl (inside g)),p.touches.mpr (.inl (inside z))⟩))).elim
  intro u v w l m n p q t a b χ k e h
  obtain ⟨x,y,f,g,j⟩ := a (restrict p e).1 h
  obtain ⟨r,s,h,i,m⟩ := b (restrict p e).2 j
  have l := D.cut (p.vertical.2.1 ▸ f.horizontal.2 : H x.tgt y.tgt v.src) h.horizontal.1 i.symm
  obtain ⟨a,b,k,_,z⟩ := square_back f h p l.1 l.2
  exact ⟨a,b,z,by rw [k.vertical.1,g],by rw [k.vertical.2.2]; exact m⟩

theorem connected (h : Flow D u l m) (e : Seamless u) : Connected D u := by
  apply criterion.mpr
  intro χ q α β a b
  have nc (k) : ¬ Break χ l k := by
    intro z
    obtain ⟨_,_,p,_⟩ := h.follows q z
    exact e p
  obtain ⟨i,l,r⟩ := h.supply q a
  obtain ⟨j,t,v⟩ := h.supply q b
  exact ((no_change nc l).trans r).symm.trans ((no_change nc t).trans v)

theorem disconnected (h : Flow D w l m) (sep : Separate l) (p : H u v w) : ¬ Connected D w := by
  obtain ⟨i,j,a,b,rfl,rfl,r,t⟩ := h.tensor p
  obtain ⟨f,g,_⟩ := List.pairwise_append.mp sep
  have left (α) (h : vertex D u α) := r.roots f h
  have right (α) (h : vertex D v α) := fun e => disjoint sep (a := α) e (t.roots g h)
  have e : constantOn D w (Below i) := by
    intro α β h
    rcases (joined p).mp h with h|h
    · exact propext ⟨fun _ => left β (endpoints h).2,fun _ => left α (endpoints h).1⟩
    exact propext ⟨fun q => (right α (endpoints h).1 q).elim,
      fun q => (right β (endpoints h).2 q).elim⟩
  have l := r.outer (.inl (inside r.pos.1))
  have q := t.outer (.inl (inside t.pos.1))
  intro c
  have k := criterion.mp c _ e ((joined p).mpr (.inl l)) ((joined p).mpr (.inr q))
  exact right _ q (k.mp (left _ l))

end Flow

open Panel
theorem connected_iff (D : Widths U) (x : Tile G) :
    Connected D (label D x) ↔ Seamless x := by
  obtain ⟨_,r⟩ := Flow.top D x
  constructor
  · intro h a b p
    have v : ∃ o, (decorate D G).run x (roots D x) o (label D x) :=
      ⟨_,(assigned D x).choose_spec.choose_spec⟩
    obtain ⟨_,q⟩ := v
    rw [(decorate D G).tensor p] at q
    generalize roots D x = m at q
    obtain ⟨_,_,k⟩ := q
    exact r.disconnected (apart [] _) k h
  intro h
  exact r.connected ((erase G).seamless (by rw [forget]; exact h))

end Ports

end
end WeakUnits.Cells.Plane
