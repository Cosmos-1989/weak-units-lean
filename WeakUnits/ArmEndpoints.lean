module
public import WeakUnits.OccurrenceWeights

@[expose] public section

/-! # All comparable pairs of minimal and maximal branches, including an isolated branch -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

/-- Minimality and maximality are tested on the full reachability
relation. Equality is allowed, for example in the one-branch case. -/
structure Ends (D : Widths U) (x : Tile G) (α β : Sigma G) : Prop where
  simple : Simple x
  first : Present x α
  last : Present x β
  left : branch D α
  right : branch D β
  comparable : α = β ∨ Earlier D x α β
  unary_arm : ∀ ⦃a⦄, Shield.Arm D x α β a → unary D (Tile.symbol a.2)

theorem of_pair (h : Shield.Pair D x α β) : Ends D x α β :=
  ⟨h.simple,h.order.first,h.order.last,h.left,h.right,.inr h.order,h.unary_arm⟩

theorem Ends.pair (h : Ends D x α β) (k : α ≠ β) : Shield.Pair D x α β :=
  ⟨h.simple,h.left,h.right,h.comparable.resolve_left k,h.unary_arm⟩

theorem Ends.restrict (h : Ends D y α β) (p : Subword x y) (e : number D x = number D y) :
    Ends D x α β := by
  have a := retains p e h.left h.first
  have b := retains p e h.right h.last
  exact ⟨h.simple.subword p,a,b,h.left,h.right,
    h.comparable.imp_right (Earlier.restrict p h.simple a b),
    fun _ t => h.unary_arm (t.imp (Earlier.lift p) (Earlier.lift p))⟩

theorem deeper (h : Earlier D x α β) (a : branch D α) (b : branch D β) : 2 ≤ height D x := by
  obtain ⟨l,m,n,p⟩ := h
  refine Nat.le_trans ?_ ((best D x).max p)
  have l : (branches D G).onGen α.2 = 1 := a
  have r : (branches D G).onGen β.2 = 1 := b
  simp only [depth_append,depth_cons,l,r]
  omega

theorem one (h : Simple x) (e : height D x ≤ 1) (a : branch D α) (p : Present x α) :
    Ends D x α α := by
  refine ⟨h,p,p,a,a,.inl rfl,?_⟩
  intro b t
  rcases dichotomy D b with g|g
  · exact (no_branch D _).mp g
  have k : 2 ≤ height D x := t.elim (fun u => deeper u g a) (fun u => deeper u a g)
  omega

theorem exists_ends (s : Simple x) (t : 0 < number D x) :
    ∃ α β, Ends D x α β := by
  rcases Nat.lt_or_ge (height D x) 2 with k|k
  · obtain ⟨l,a,m,e,_,b⟩ := begin_at D (height_pos D t)
    have h := (best D x).path
    rw [e] at h
    obtain ⟨_,_,u⟩ := h
    exact ⟨a,a,one s (Nat.le_of_lt_succ k) b (at_mark u)⟩
  obtain ⟨e⟩ := extremes D k
  exact ⟨_,_,of_pair (Shield.pair s (best D x).toLongest e)⟩

end
end WeakUnits.Cells.Plane.Paths.Arms
