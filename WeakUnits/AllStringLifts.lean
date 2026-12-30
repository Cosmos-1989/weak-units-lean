module
public import WeakUnits.StrongPadding

@[expose] public section

/-! # Unique lifting of labelled strings across local lifts of binary products -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
variable {good : Tile G → Prop}

theorem division_unique (l : f.Lifts good) (h : good x) :
    Function.Injective (fun d : Division x => d.mappedBy f) := by
  rintro ⟨P,i,s,v⟩ ⟨Q,j,t,w⟩ e
  obtain rfl : P = Q := congrArg Division.shape e
  have k : f.strip s = f.strip t := eq_of_heq (Division.mk.inj e).2
  obtain rfl : s = t := l.strip_unique (v.trans w.symm) (v.symm ▸ h) k
  rfl

theorem division_lift (l : f.Lifts good) (h : good x) :
    Function.Surjective (fun d : Division x => d.mappedBy f) := by
  rintro ⟨P,i,r,v⟩
  obtain ⟨s,a,e⟩ := l.strip_exists r v.symm h
  subst r
  exact ⟨⟨P,i,s,a⟩,rfl⟩

theorem lift_strings (l : f.Lifts good) (h : good x) :
    Function.Injective (replace f (x := x)) ∧ Function.Surjective (replace f (x := x)) := by
  constructor
  · intro a b e
    obtain ⟨d,rfl⟩ := line_onto a
    obtain ⟨u,rfl⟩ := line_onto b
    rw [← line_replace,← line_replace] at e
    exact congrArg line (division_unique l h (line_injective e))
  intro a
  obtain ⟨d,rfl⟩ := line_onto a
  obtain ⟨u,rfl⟩ := division_lift l h d
  exact ⟨line u,(line_replace _ _).symm⟩

end
end WeakUnits.Cells.Plane.Tiling
