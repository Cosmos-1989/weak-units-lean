module
public import WeakUnits.BinaryStrictProducts

@[expose] public section

/-! # The composition relations in the iterated enrichment of sets -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {V : Cartesian} {n : Nat} {A : Enriched V} {a b c : A.Obj}
    {D : Description V n} {F : Family V} {x : (theta n).Obj}

/-- Composition in the enriched category itself. The middle object
occurs once, so nonmatching pairs are excluded. -/
def Across (p : Pairing F) (A : Enriched V) (s t u : Slot F A) : Prop :=
  ∃ (a b c : A.Obj) (f : F.obj (A.hom a b)) (g : F.obj (A.hom b c)),
    s = ⟨a,b,f⟩ ∧ t = ⟨b,c,g⟩ ∧ u = ⟨a,c,horizontal p f g⟩

/-- A composition performed in a hom object. -/
def Within (F : Family V) (r : ∀ X : V.Obj, F.obj X → F.obj X → F.obj X → Prop)
    (A : Enriched V) (s t u : Slot F A) : Prop :=
  ∃ (a b : A.Obj) (f g k : F.obj (A.hom a b)),
    s = ⟨a,b,f⟩ ∧ t = ⟨a,b,g⟩ ∧ u = ⟨a,b,k⟩ ∧ r _ f g k

abbrev TopCells (n : Nat) (T : (strict n).Obj) := (cells n n).obj T

def axis₀ (n : Nat) (T : (strict (n+1)).Obj) (a b c : TopCells (n+1) T) :=
  Across (pairs n n) T a b c

def axis₁ (n : Nat) (T : (strict (n+2)).Obj) (a b c : TopCells (n+2) T) :=
  Within (cells (n+1) (n+1)) (axis₀ n) T a b c

def axis₂ (n : Nat) (T : (strict (n+3)).Obj) (a b c : TopCells (n+3) T) :=
  Within (cells (n+2) (n+2)) (axis₁ n) T a b c

theorem axis₀_triangle (n : Nat) {T : (strict (n+1)).Obj} {a b c : TopCells (n+1) T}
    (h : axis₀ n T a b c) :
    Triangle (C := theta n) (N (n := n+1) T) (disk n n)
      ((globular (n+1) (n+1)).name a) ((globular (n+1) (n+1)).name b)
      ((globular (n+1) (n+1)).name c) := by
  obtain ⟨i,j,k,f,g,rfl,rfl,rfl⟩ := h
  exact (globular n n).triangle (A := T) (a := i) (b := j) (c := k) (pairs n n) f g

theorem axis₁_triangle (n : Nat) {T : (strict (n+2)).Obj} {a b c : TopCells (n+2) T}
    (h : axis₁ n T a b c) :
    Triangle (C := theta n) (homs (C := theta (n+1)) (N (n := n+2) T)) (disk n n)
      ((globular (n+2) (n+2)).name a) ((globular (n+2) (n+2)).name b)
      ((globular (n+2) (n+2)).name c) := by
  obtain ⟨i,j,f,g,k,rfl,rfl,rfl,v⟩ := h
  exact (axis₀_triangle n v).map (Reading.suspendAt (description (n+1)) T i j)

theorem axis₂_triangle (n : Nat) {T : (strict (n+3)).Obj} {a b c : TopCells (n+3) T}
    (h : axis₂ n T a b c) :
    Triangle (C := theta n)
      (homs (C := theta (n+1)) (homs (C := theta (n+2)) (N (n := n+3) T))) (disk n n)
      ((globular (n+3) (n+3)).name a) ((globular (n+3) (n+3)).name b)
      ((globular (n+3) (n+3)).name c) := by
  obtain ⟨i,j,f,g,k,rfl,rfl,rfl,v⟩ := h
  exact (axis₁_triangle n v).map
    ((Reading.suspendAt (description (n+2)) T i j).pull (suspension (theta (n+1))))

end
end WeakUnits.StrictTower.Globes
