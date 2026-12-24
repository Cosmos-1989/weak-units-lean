module
public import WeakUnits.HeightImage

@[expose] public section

/-! # Recovering horizontal cuts through a substitution by seamless boxes -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Band Panel
variable {G K : U.Ends → Type} {x y z : Tile G} {D : Widths U}

namespace Subst
variable (f : Subst G K)

def Unsplit := ∀ {w} (g : G w), Seamless (f.act (Tile.symbol g))

theorem recover (D : Widths U) (e : f.Unsplit) (x : Tile G) :
    ∀ {a b}, H a b (f.act x) → ∃ u v, H u v x ∧ f.act u = a ∧ f.act v = b := by
  refine Tile.induction (F := fun x => ∀ {a b}, H a b (f.act x) →
    ∃ u v, H u v x ∧ f.act u = a ∧ f.act v = b) ?_ ?_ ?_ x
  · intro w g a b h
    exact (e g h).elim
  · intro x y z p l r a b q
    rcases Seam.separate D (f.products p) q with ⟨rfl,rfl⟩|⟨c,i,j⟩|⟨c,i,j⟩
    · exact ⟨_,_,p,rfl,rfl⟩
    · obtain ⟨u,v,k,rfl,rfl⟩ := l i
      obtain ⟨s,m,n⟩ := h_assoc k p
      exact ⟨_,_,n,rfl,(f.products m).unique j⟩
    obtain ⟨u,v,k,rfl,rfl⟩ := r i
    obtain ⟨s,m,n⟩ := h_reverse k p
    exact ⟨_,_,n,(f.products m).unique j,rfl⟩
  intro x y z p l r a b q
  obtain ⟨i,j,k,m,s,t,h,g⟩ := Seam.distribute D (f.products p) q
  obtain ⟨u,v,d,rfl,rfl⟩ := l s
  obtain ⟨w,o,c,rfl,rfl⟩ := r t
  obtain ⟨_,_,l,r,both⟩ := square_back d c p h.vertical.2.1 g.vertical.2.1
  exact ⟨_,_,both,(f.products l).unique h,(f.products r).unique g⟩

theorem seamless_image (D : Widths U) (e : f.Unsplit) (h : Seamless x) : Seamless (f.act x) := by
  intro a b q
  obtain ⟨_,_,p,_⟩ := f.recover D e x q
  exact h p

theorem weight_image (W : Weight G) (R : Weight K)
    (e : ∀ {w} (g : G w), R.count (f.act (Tile.symbol g)) = W.onGen g) (x : Tile G) :
    R.count (f.act x) = W.count x := by
  refine Tile.induction (F := fun x => R.count (f.act x) = W.count x) e ?_ ?_ x
  all_goals
    intro a b c p l r
    rw [W.add p,R.add (f.products p),l,r]

theorem number_image (D : Widths U)
    (e : ∀ {w} (g : G w), number D (f.act (Tile.symbol g)) = number D (Tile.symbol g))
    (x : Tile G) : number D (f.act x) = number D x :=
  f.weight_image _ _ e x


end Subst

end
end WeakUnits.Cells.Plane
