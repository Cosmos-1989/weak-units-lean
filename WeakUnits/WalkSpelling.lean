module
public import WeakUnits.PositiveWidths
public import WeakUnits.WordPathTheorem

@[expose] public section

/-! # Nonempty graph walks are exactly the arrows of the first free layer -/
namespace WeakUnits.Cells.Plane.PathCode
open Native Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Native.FreeSource Native.Diagram Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type} {X Y : Shape (theta 0)}

def graphOf (E : (objects O).Ends → Type) : Incidence (Sigma E) :=
  ⟨O,fun i => i.1.src,fun i => i.1.tgt⟩

abbrev WalkArrow (E : (objects O).Ends → Type) := Arrow (graphOf E)

theorem walk_of_spells {a : List (Sigma E)} {x : Piece (paths E)} (h : Spells a x) :
    (graphOf E).Walk x.wall.src a x.wall.tgt := by
  induction h with
  | single e => exact Walk.single _ e
  | @cons e l x y s p ih =>
    have u : y.wall.src = e.1.src := congrArg (fun z : Piece (objects O) => z.val) p.line.1
    have v : e.1.tgt = x.wall.src := congrArg (fun z : Piece (objects O) => z.val) p.line.2.1
    have w : y.wall.tgt = x.wall.tgt := congrArg (fun z : Piece (objects O) => z.val) p.line.2.2
    exact .cons e u.symm (by change (graphOf E).Walk e.1.tgt l y.wall.tgt; rw [v,w]; exact ih)

def encode (x : Piece (paths E)) : WalkArrow E :=
  ⟨_,_,_,walk_of_spells (spelled x)⟩

theorem faithful : Function.Injective (encode (E := E)) :=
  fun _ _ h => word_injective (congrArg Arrow.word h)

theorem nonempty (x : Piece (paths E)) : ¬ (graphOf E).paths.Idle (encode x) := by
  intro h
  have k : word x = [] := idle_iff.mp h
  have u := (spelled x).pos
  rw [k] at u
  exact Nat.lt_irrefl 0 u

theorem spelling_of_walk {a b : (graphOf E).Obj} {s : List (Sigma E)} (h : (graphOf E).Walk a s b)
    (u : s ≠ []) : ∃ z : (paths E).X (bd (A := objects O) (a := PUnit.unit) a b),
      word (E := E) ⟨_,z⟩ = s := by
  induction h with
  | nil => contradiction
  | @cons i x y t f g ih =>
    subst x
    by_cases p : t = []
    · subst t
      obtain rfl := Walk.empty.mp g
      exact ⟨includeGen _ i.2,rfl⟩
    obtain ⟨z,rfl⟩ := ih p
    let j : (objects O).next.P 0 i.1 (bd (A := objects O) (a := PUnit.unit) i.1.tgt y)
        (bd (A := objects O) (a := PUnit.unit) i.1.src y) := high (by decide) _ _ _
    exact ⟨_,cat (Product.join (A := paths E) j (includeGen _ i.2) z)⟩

theorem realizes {p : WalkArrow E} (h : ¬ (graphOf E).paths.Idle p)
    {a b : O} (s : p.src = a) (t : p.dst = b) :
    ∃ z : (paths E).X (bd (A := objects O) (a := PUnit.unit) a b), encode ⟨_,z⟩ = p := by
  subst a b
  obtain ⟨z,u⟩ := spelling_of_walk p.walk (mt idle_iff.mpr h)
  exact ⟨z,Arrow.ext rfl rfl u⟩

end
end WeakUnits.Cells.Plane.PathCode
