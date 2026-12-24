module
public import WeakUnits.PortInvariants

@[expose] public section

/-! # An exposed port exposes its whole side, and every unary box has fixed neighbours -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

def Sides (D : Widths U) (x : Tile G) :=
  ∀ ⦃i j k r l m n h α⦄,
    travel D x i j (l ++ α :: m) → travel D x k r (n ++ α :: h) →
    InvariantIn D α i k l n ∧ InvariantOut D α j r m h

theorem sides (D : Widths U) (e : Simple x) : Sides D x := by
  revert e
  refine Tile.induction (F := fun x => Simple x → Sides D x) ?_ ?_ ?_ x
  · intro w g _ i j k r l m n h α p q
    obtain ⟨rfl,rfl,rfl⟩ := at_single p
    obtain ⟨rfl,_,rfl⟩ := at_single q
    have a := bound D _ p
    have b := bound D _ q
    refine ⟨⟨Iff.rfl,fun u => ⟨rfl,fun _ => ?_⟩⟩,⟨Iff.rfl,fun u => ⟨rfl,fun _ => ?_⟩⟩⟩
    · have t : D.len (Tile.symbol g).src = 1 := u.1; omega
    have t : D.len (Tile.symbol g).tgt = 1 := u.2; omega
  · intro x y z t u v s i j k r l m n h α p q
    rw [horizontal D t] at p q
    rcases p with p|⟨_,_,rfl,rfl,p⟩ <;> rcases q with q|⟨_,_,rfl,rfl,q⟩
    · exact u (s.subword (.left t)) p q
    · exact (s.disjoint t (at_mark p) (at_mark q)).elim
    · exact (s.disjoint t (at_mark q) (at_mark p)).elim
    obtain ⟨a,b⟩ := v (s.subword (.right t)) p q
    exact ⟨a.add _,b.add _⟩
  intro x y z t u v s i j k r l m n h α p q
  rcases (present_sum t).mp (at_mark p) with a|a
  · obtain ⟨_,_,_,f,w,rfl⟩ := at_left t s a p
    obtain ⟨_,_,_,g,d,rfl⟩ := at_left t s a q
    obtain ⟨b,c⟩ := u (s.subword (.left t)) f g
    exact ⟨b,c.extend w d⟩
  obtain ⟨_,_,_,w,f,rfl⟩ := at_right t s a p
  obtain ⟨_,_,_,d,g,rfl⟩ := at_right t s a q
  obtain ⟨b,c⟩ := v (s.subword (.right t)) f g
  exact ⟨b.extend w d,c⟩

theorem Path.sides_at (s : Simple x) (p : Path D x (l ++ α :: m))
    (q : Path D x (n ++ α :: h)) :
    ((l = [] ↔ n = []) ∧ (m = [] ↔ h = [])) ∧
    (unary D (Tile.symbol α.2) → l.getLast? = n.getLast? ∧ m.head? = h.head?) := by
  obtain ⟨_,_,a⟩ := p
  obtain ⟨_,_,b⟩ := q
  obtain ⟨f,g⟩ := sides D s a b
  exact ⟨⟨f.1,g.1⟩,fun u => ⟨(f.2 u).1,(g.2 u).1⟩⟩

end Paths

end
end WeakUnits.Cells.Plane
