module
public import WeakUnits.ColourDecomposition

@[expose] public section

/-! # Connected words with at least two branches have strict minimizing pairs -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

/-- An isolated branch together with its two families of arms is a
union of components of the incidence graph. -/
def localPart (D : Widths U) (x : Tile G) (α γ : Sigma G) :=
  Shield.Arm D x α α γ ∨ γ = α

theorem propagates (h : Ends D x α α) (t : Adjacent D x γ δ) :
    localPart D x α γ → localPart D x α δ := by
  rintro ((p|p)|rfl)
  · rcases t.next h.simple (h.unary_arm (.inl p)) p with r|r
    · exact .inr r
    exact .inl (.inl r)
  · exact .inl (.inr (Earlier.trans h.simple p t.earlier))
  exact .inl (.inr t.earlier)

theorem backwards (h : Ends D x α α) (t : Adjacent D x γ δ) :
    localPart D x α δ → localPart D x α γ := by
  rintro ((p|p)|rfl)
  · exact .inl (.inl (Earlier.trans h.simple t.earlier p))
  · rcases t.prev h.simple (h.unary_arm (.inr p)) p with r|r
    · exact .inr r
    exact .inl (.inr r)
  exact .inl (.inl t.earlier)

theorem isolated (h : Ends D x α α) (c : Seamless x) : number D x ≤ 1 := by
  have f : Colour.Fixed D x (localPart D x α) :=
    Colour.connected_steps fun _ _ t => propext ⟨propagates h t,backwards h t⟩
  apply Nat.le_trans (compare (branches D G) (mark α) ?_) (h.simple α)
  intro b t
  have v : localPart D x α b := (Colour.constant f c h.first t).mp (.inr rfl)
  rcases v with v|rfl
  · have e := (no_branch D _).mpr (h.unary_arm v)
    rw [number,Weight.single] at e
    rw [e]
    exact Nat.zero_le _
  exact Nat.le_of_eq (h.left.trans (mark_self _).symm)

theorem proper (h : Ends D x α β) (c : Seamless x) (b : 2 ≤ number D x) :
    Shield.Pair D x α β := by
  apply h.pair
  rintro rfl
  exact Nat.not_lt_of_ge (isolated h c) b

theorem minimum_pair (s : Simple x) (c : Seamless x) (b : 2 ≤ number D x) :
    ∃ α β, Shield.Pair D x α β ∧ least D x = total D x α β := by
  obtain ⟨a,d,h,t⟩ := optimum s (Nat.lt_of_lt_of_le (by decide : 0 < 2) b)
  exact ⟨a,d,proper h c b,t⟩

end
end WeakUnits.Cells.Plane.Paths.Arms
