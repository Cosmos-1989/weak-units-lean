module
public import WeakUnits.AdjacentPorts

@[expose] public section

/-! # An input or output next to a missing seam has a path to a branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

theorem nearIn (x : Tile G) : NearIn D x := by
  refine Tile.induction (F := NearIn D) (fun g => NearIn.atom _ g) (fun h a b => NearIn.across _ h a b) ?_ x
  intro x y z p l r k a b
  rw [p.vertical.1] at b
  rcases l _ a b with ⟨u,v,f,rfl⟩|⟨h,g⟩
  · have j := D.short_left f.horizontal.2
    rw [p.vertical.2.1] at j
    rcases r _ (D.pos _) j with ⟨m,n,g,h⟩|⟨e,t⟩
    · have w := D.cut (p.vertical.2.1 ▸ f.horizontal.2 : H u.tgt v.tgt y.src) g.horizontal.1 h.symm
      obtain ⟨s,_,t,_,v⟩ := square_back f g p w.1 w.2
      exact .inl ⟨_,_,v,congrArg D.len t.vertical.1⟩
    obtain ⟨⟨_,i⟩,⟨_,j⟩⟩ := straddle D f
    exact .inr ⟨e.back p i,t.back p j⟩
  exact .inr ⟨h.down p,g.down p⟩

theorem nearOut (x : Tile G) : NearOut D x := by
  refine Tile.induction (F := NearOut D) (fun g => NearOut.atom _ g) (fun h a b => NearOut.across _ h a b) ?_ x
  intro x y z p l r k a b
  rw [p.vertical.2.2] at b
  rcases r _ a b with ⟨u,v,f,rfl⟩|⟨h,g⟩
  · have j := D.short_left f.horizontal.1
    rw [← p.vertical.2.1] at j
    rcases l _ (D.pos _) j with ⟨m,n,g,h⟩|⟨e,t⟩
    · have w := D.cut (p.vertical.2.1 ▸ g.horizontal.2 : H m.tgt n.tgt y.src) f.horizontal.1 h
      obtain ⟨s,_,t,_,v⟩ := square_back g f p w.1 w.2
      exact .inl ⟨_,_,v,congrArg D.len t.vertical.2.2⟩
    obtain ⟨⟨_,i⟩,⟨_,j⟩⟩ := straddle D f
    exact .inr ⟨e.forth p i,t.forth p j⟩
  exact .inr ⟨h.up p,g.up p⟩

end Paths

end
end WeakUnits.Cells.Plane
