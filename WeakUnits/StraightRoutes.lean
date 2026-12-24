module
public import WeakUnits.PadRank

@[expose] public section

/-! # Parallel bands of unary boxes of constant length -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
open Band Panel
variable {G : U.Ends → Type} {x y z : Tile G} {D : Widths U} {m n : Nat}

abbrev silent (n : Nat) : List Nat := List.replicate n 0

theorem silent_add (m n : Nat) : silent (m+n) = silent m ++ silent n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m h => rw [Nat.succ_add]; exact congrArg (List.cons _) h

theorem silent_sum (n : Nat) : (silent n).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n h => change 0 + (silent n).sum = 0; rw [h]

structure Straight (D : Widths U) (n : Nat) (x : Tile G) : Prop where
  boundary : x.tgt = x.src
  free : number D x = 0
  lines : ∀ {i j l}, travel D x i j l → i = j ∧ l.flatMap (bits D G) = silent n

namespace Straight

theorem single {w} (g : G w) (e : (Tile.symbol g).tgt = (Tile.symbol g).src)
    (s : D.len (Tile.symbol g).src = 1) : Straight D 1 (Tile.symbol g) := by
  have f := (no_branch D g).mpr ⟨s,by rw [e,s]⟩
  refine ⟨e,f,?_⟩
  intro i j l h
  rw [Paths.single] at h
  obtain ⟨a,b,rfl⟩ := h
  rw [e,s] at b
  rw [s] at a
  exact ⟨by omega,congrArg (fun t => [t]) f⟩

theorem across (p : H x y z) (a : Straight D n x) (b : Straight D n y) : Straight D n z := by
  have t := p.horizontal.2
  rw [a.boundary,b.boundary] at t
  refine ⟨t.unique p.horizontal.1,by rw [number_add D p,a.free,b.free],?_⟩
  intro i j l h
  rw [horizontal D p] at h
  rcases h with h | ⟨r,s,rfl,rfl,h⟩
  · exact a.lines h
  obtain ⟨e,f⟩ := b.lines h
  exact ⟨by rw [e,a.boundary],f⟩

theorem down (p : Vt x y z) (a : Straight D m x) (b : Straight D n y) : Straight D (m+n) z := by
  obtain ⟨s,e,t⟩ := p.vertical
  refine ⟨by rw [t,b.boundary,← e,a.boundary,s],by rw [number_add D p,a.free,b.free],?_⟩
  intro i j l h
  rw [vertical D p] at h
  obtain ⟨k,r,u,g,w,rfl⟩ := h
  obtain ⟨v,f⟩ := a.lines g
  obtain ⟨d,c⟩ := b.lines w
  exact ⟨v.trans d,by rw [List.flatMap_append,f,c,silent_add]⟩

theorem read (a : Straight D n x) {i j : Nat} {r : List Nat} :
    reads D (bits D G) x i j r ↔ i < D.len x.src ∧ i = j ∧ r = silent n := by
  constructor
  · rintro ⟨l,p,rfl⟩
    exact ⟨(bound D x p).1,a.lines p⟩
  rintro ⟨h,rfl,rfl⟩
  obtain ⟨j,l,v⟩ := start D x h
  obtain ⟨rfl,z⟩ := a.lines v
  exact ⟨_,v,z⟩

end Straight

end Paths

end
end WeakUnits.Cells.Plane
