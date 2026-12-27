module
public import WeakUnits.ArmRenaming

@[expose] public section

/-! # Directed paths and precedence under occurrence renaming -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Rename
variable (f : ∀ w, G w → K w)

theorem singleton_map {A B : Type} (u : A → B) (m : List A) :
    m.flatMap (fun a => [u a]) = m.map u := by
  induction m <;> simp_all

theorem moves (D : Widths U) {m : List (Sigma K)} :
    travel D (act f x) i j m ↔ ∃ l, travel D x i j l ∧ l.map (send f) = m := by
  have c : Computes D (fun a => [send f a]) (Subst.rename f) (fun b => [b]) := by
    intro w g
    change reads D _ (Tile.symbol (f w g)) = _
    funext i j r
    apply propext
    rw [reads_gen,reads_gen]
  have q := congrFun (congrFun (congrFun
    (computes D _ (Subst.rename f) _ c x) i) j) m
  have trivial (m : List (Sigma K)) : m.flatMap (fun a => [a]) = m := by induction m <;> simp_all
  simp only [reads,trivial,singleton_map] at q
  simpa using (Iff.of_eq q)

theorem paths {m : List (Sigma K)} :
    Path D (act f x) m ↔ ∃ l, Path D x l ∧ l.map (send f) = m := by
  constructor
  · rintro ⟨i,j,t⟩
    obtain ⟨l,h,rfl⟩ := (moves f D).mp t
    exact ⟨_,⟨i,j,h⟩,rfl⟩
  rintro ⟨l,⟨i,j,h⟩,rfl⟩
  exact ⟨i,j,(moves f D).mpr ⟨l,h,rfl⟩⟩

theorem earlier (t : Earlier D x α β) :
    Earlier D (act f x) (send f α) (send f β) := by
  obtain ⟨l,m,n,h⟩ := t
  refine ⟨l.map (send f),m.map (send f),n.map (send f),(paths f).mpr ⟨_,h,?_⟩⟩
  simp only [List.map_append,List.map_cons]

theorem reflect (s : Simple (act f x)) (a : Present x α) (b : Present x β)
    (h : Earlier D (act f x) (send f α) (send f β)) : Earlier D x α β := by
  obtain ⟨l,m,n,t⟩ := h
  obtain ⟨w,p,k⟩ := (paths f).mp t
  obtain ⟨l',m',rfl,_,k⟩ := List.map_eq_append_iff.mp k
  obtain ⟨u,w,rfl,h,k⟩ := List.map_eq_cons_iff.mp k
  obtain ⟨b',q,rfl,_,k⟩ := List.map_eq_append_iff.mp k
  obtain ⟨v,n',rfl,g,_⟩ := List.map_eq_cons_iff.mp k
  have e : Earlier D x u v := ⟨l',b',n',p⟩
  rwa [injective f s e.first a h,injective f s e.last b g] at e

end Rename
end
end WeakUnits.Cells.Plane.Paths.Arms
