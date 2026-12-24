module
public import WeakUnits.RouteAtBox

@[expose] public section

/-! # Recombining any incoming and outgoing paths meeting the same named box -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

def Splice (D : Widths U) (x : Tile G) :=
  ∀ ⦃i j k r l m n h α⦄,
    travel D x i j (l ++ α :: m) → travel D x k r (n ++ α :: h) →
    travel D x i r (l ++ α :: h)

theorem splice (D : Widths U) (e : Simple x) : Splice D x := by
  revert e
  refine Tile.induction (F := fun x => Simple x → Splice D x) ?_ ?_ ?_ x
  · intro w g _ i j k r l m n h α p q
    obtain ⟨rfl,rfl,rfl⟩ := at_single p
    obtain ⟨rfl,_,rfl⟩ := at_single q
    exact ⟨p.1,q.2.1,rfl⟩
  · intro x y z t u v s i j k r l m n h α p q
    rw [horizontal D t] at p q ⊢
    rcases p with p|⟨_,_,rfl,rfl,p⟩ <;> rcases q with q|⟨_,_,rfl,rfl,q⟩
    · exact .inl (u (s.subword (.left t)) p q)
    · exact (s.disjoint t (at_mark p) (at_mark q)).elim
    · exact (s.disjoint t (at_mark q) (at_mark p)).elim
    exact .inr ⟨_,_,rfl,rfl,v (s.subword (.right t)) p q⟩
  intro x y z t u v s i j k r l m n h α p q
  rw [vertical D t]
  rcases (present_sum t).mp (at_mark p) with a|a
  · obtain ⟨_,_,_,f,_⟩ := at_left t s a p
    obtain ⟨_,_,_,g,w,rfl⟩ := at_left t s a q
    exact ⟨_,_,_,u (s.subword (.left t)) f g,w,by rw [List.append_assoc,List.cons_append]⟩
  obtain ⟨_,_,_,w,f,rfl⟩ := at_right t s a p
  obtain ⟨_,_,_,_,g,_⟩ := at_right t s a q
  exact ⟨_,_,_,w,v (s.subword (.right t)) f g,List.append_assoc ..⟩

theorem Path.splice_at (s : Simple x) (p : Path D x (l ++ α :: m))
    (q : Path D x (n ++ α :: h)) : Path D x (l ++ α :: h) := by
  obtain ⟨_,_,a⟩ := p
  obtain ⟨_,_,b⟩ := q
  exact ⟨_,_,splice D s a b⟩

theorem Earlier.irrefl (s : Simple x) (a : Sigma G) : ¬ Earlier D x a a := by
  rintro ⟨l,m,n,_,_,p⟩
  have t := Nat.le_trans (limit D (mark a) p) (s a)
  rw [append,tally_cons,append,tally_cons,mark_self] at t
  omega

theorem Earlier.trans (s : Simple x) (p : Earlier D x α β) (q : Earlier D x β γ) :
    Earlier D x α γ := by
  obtain ⟨l,m,n,p⟩ := p
  obtain ⟨t,u,v,q⟩ := q
  have h : Path D x ((l ++ α :: m) ++ β :: n) :=
    by rw [List.append_assoc,List.cons_append]; exact p
  exact ⟨l,m ++ β :: u,v,by
    simpa only [List.append_assoc,List.cons_append] using (Path.splice_at s h q)⟩

end Paths

end
end WeakUnits.Cells.Plane
