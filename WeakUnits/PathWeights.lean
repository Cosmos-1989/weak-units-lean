module
public import WeakUnits.PortRoutes

@[expose] public section

/-! # Counting marked occurrences along complete directed paths -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

open Band
def tally (W : Weight G) (l : List (Sigma G)) := (l.map (fun t => W.onGen t.2)).sum

theorem append (W : Weight G) (a b : List (Sigma G)) :
    tally W (a ++ b) = tally W a + tally W b := by simp [tally]

theorem head (W : Weight G) (a : Sigma G) : tally W [a] = W.onGen a.2 := rfl

theorem tally_all (l : List (Sigma G)) : tally (Weight.all G) l = l.length := by
  induction l with
  | nil => rfl
  | cons a t h =>
    change tally _ ([a] ++ t) = _
    rw [append,h,head,List.length_cons,Nat.add_comm]
    rfl

theorem limit (W : Weight G) (p : travel D x i j l) : tally W l ≤ W.count x := by
  revert i j l
  refine Tile.induction (F := fun x => ∀ {i j l}, travel D x i j l → tally W l ≤ W.count x)
    ?_ ?_ ?_ x
  · intro _ g _ _ l p
    rw [single] at p
    obtain ⟨_,_,rfl⟩ := p
    exact Nat.le_refl _
  · intro x y z h a b i j l p
    rw [horizontal D h] at p
    rw [W.add h]
    rcases p with r|⟨_,_,_,_,r⟩
    · exact Nat.le_trans (a r) (Nat.le_add_right _ _)
    exact Nat.le_trans (b r) (Nat.le_add_left _ _)
  intro x y z h a b i j l p
  rw [vertical D h] at p
  obtain ⟨_,_,_,u,v,rfl⟩ := p
  rw [W.add h,append]
  exact Nat.add_le_add (a u) (b v)

theorem length (p : travel D x i j l) : l.length ≤ area x :=
  (tally_all l) ▸ (Weight.total x) ▸ limit D (Weight.all G) p

theorem reaches (W : Weight G) (h : 0 < W.count x) :
    ∃ i j l, travel D x i j l ∧ 0 < tally W l := by
  revert h
  refine Tile.induction (F := fun x => 0 < W.count x → ∃ i j l, travel D x i j l ∧ 0 < tally W l)
    ?_ ?_ ?_ x
  · intro w g h
    exact ⟨0,0,_,⟨D.pos _,D.pos _,rfl⟩,h⟩
  · intro x y z p a b h
    rw [horizontal D p]
    rw [W.add p] at h
    by_cases e : 0 < W.count x
    · obtain ⟨_,_,_,r,v⟩ := a e
      exact ⟨_,_,_,.inl r,v⟩
    obtain ⟨_,_,_,r,v⟩ := b (by omega)
    exact ⟨_,_,_,.inr ⟨_,_,rfl,rfl,r⟩,v⟩
  intro x y z p a b h
  rw [vertical D p]
  rw [W.add p] at h
  by_cases e : 0 < W.count x
  · obtain ⟨_,_,_,r,v⟩ := a e
    obtain ⟨_,_,t⟩ := start D y (p.vertical.2.1 ▸ (bound D x r).2)
    exact ⟨_,_,_,⟨_,_,_,r,t,rfl⟩,by rw [append]; omega⟩
  obtain ⟨_,_,_,r,v⟩ := b (by omega)
  obtain ⟨_,_,t⟩ := finish D x (p.vertical.2.1.symm ▸ (bound D y r).1)
  exact ⟨_,_,_,⟨_,_,_,t,r,rfl⟩,by rw [append]; omega⟩

abbrev depth (l : List (Sigma G)) := tally (branches D G) l

end Paths

end
end WeakUnits.Cells.Plane
