module
public import WeakUnits.RouteGrade

@[expose] public section

/-! # Reading a list of symbols along a route, with expansion at each visited box -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {K : U.Ends → Type} {T : Type}

abbrev Code (G : U.Ends → Type) (T : Type) := Sigma G → List T

def reads (D : Widths U) (c : Code G T) (x : Tile G) (i j : Nat) (r : List T) :=
  ∃ l, travel D x i j l ∧ l.flatMap c = r

variable (D : Widths U) (c : Code G T) {r : List T}

theorem reads_gen {w} (g : G w) : reads D c (Tile.symbol g) i j r ↔
    i < D.len (Tile.symbol g).src ∧ j < D.len (Tile.symbol g).tgt ∧ c ⟨w,g⟩ = r := by
  constructor
  · rintro ⟨l,⟨a,b,rfl⟩,e⟩
    exact ⟨a,b,by simpa using e⟩
  rintro ⟨a,b,e⟩
  exact ⟨_,⟨a,b,rfl⟩,by simpa using e⟩

theorem reads_side (p : H x y z) : reads D c z i j r ↔
    reads D c x i j r ∨ ∃ a b, i = D.len x.src + a ∧ j = D.len x.tgt + b ∧ reads D c y a b r := by
  unfold reads
  rw [horizontal D p]
  constructor
  · rintro ⟨l,h|⟨a,b,u,v,h⟩,e⟩
    · exact .inl ⟨l,h,e⟩
    exact .inr ⟨a,b,u,v,l,h,e⟩
  rintro (⟨l,h,e⟩|⟨a,b,u,v,l,h,e⟩)
  · exact ⟨l,.inl h,e⟩
  exact ⟨l,.inr ⟨a,b,u,v,h⟩,e⟩

theorem reads_seq (p : Vt x y z) : reads D c z i j r ↔
    ∃ k m n, reads D c x i k m ∧ reads D c y k j n ∧ r = m ++ n := by
  unfold reads
  rw [vertical D p]
  constructor
  · rintro ⟨_,⟨k,m,n,t,u,rfl⟩,rfl⟩
    exact ⟨k,_,_,⟨m,t,rfl⟩,⟨n,u,rfl⟩,List.flatMap_append⟩
  rintro ⟨k,_,_,⟨m,t,rfl⟩,⟨n,u,rfl⟩,rfl⟩
  exact ⟨_,⟨k,m,n,t,u,rfl⟩,List.flatMap_append⟩

variable (f : Subst G K) (d : Code K T)

def Computes := ∀ {w} (g : G w), reads D d (f.act (Tile.symbol g)) = reads D c (Tile.symbol g)

theorem computes (h : Computes D c f d) (x : Tile G) : reads D d (f.act x) = reads D c x := by
  refine Tile.induction (F := fun x => reads D d (f.act x) = reads D c x) h ?_ ?_ x
  · intro x y z p l t
    funext i j r
    apply propext
    rw [reads_side D d (f.products p),reads_side D c p,l,t]
    rfl
  intro x y z p l t
  funext i j r
  apply propext
  rw [reads_seq D d (f.products p),reads_seq D c p,l,t]

end Paths

end
end WeakUnits.Cells.Plane
