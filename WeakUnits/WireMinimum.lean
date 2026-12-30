module
public import WeakUnits.BoxTrails

@[expose] public section

/-! # Computing the exterior minimum from successive port crossings -/
namespace WeakUnits.Cells.Plane.Tiling.Wires
open Native Band Panel Paths
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {D : Widths U} {i j : Nat} {l : List (Sigma G)}
noncomputable section
open scoped Classical
abbrev Lists (G : U.Ends → Type) := List (Sigma G) → Prop

def precedes (v : Lists G) (a b : Sigma G) :=
  ∃ l m n, v (l ++ a :: (m ++ b :: n))

def onArm (v : Lists G) (a b c : Sigma G) := precedes v c a ∨ precedes v b c

def admissible (D : Widths U) (x : Tile G) (v : Lists G) (a b : Sigma G) :=
  Simple x ∧ Present x a ∧ Present x b ∧ branch D a ∧ branch D b ∧
    (a = b ∨ precedes v a b) ∧ ∀ ⦃c⦄, onArm v a b c → unary D (Tile.symbol c.2)

/-- A unary occurrence on two paths gets counted only once. -/
def cost (x : Tile G) (v : Lists G) (a b : Sigma G) :=
  Weight.count (G := G) ⟨fun g => if onArm v a b ⟨_,g⟩ then 1 else 0⟩ x

def minimum (D : Widths U) (x : Tile G) (n : Nat) :=
  let v := routes D x
  (number D x = 0 ∧ n = 0) ∨ ∃ a b, admissible D x v a b ∧ n = cost x v a b ∧
    ∀ c d, admissible D x v c d → n ≤ cost x v c d

def decrease (D : Widths U) (x : Tile G) (y : Tile K) :=
  number D y < number D x ∨ (number D y = number D x ∧
    ∃ m n, minimum D y m ∧ minimum D x n ∧ m < n)

variable {x : Tile G} {a b : Sigma G} {n : Nat}

theorem admissible_iff : admissible D x (Path D x) a b ↔ Arms.Ends D x a b :=
  ⟨fun ⟨s,p,q,i,j,c,w⟩ => ⟨s,p,q,i,j,c,w⟩,
   fun h => ⟨h.simple,h.first,h.last,h.left,h.right,h.comparable,h.unary_arm⟩⟩

theorem minimum_eq : minimum D x n ↔ Minimum D x n := by
  simp only [minimum,exact_routes,admissible_iff]
  rfl

theorem decrease_iff {y : Tile K} : decrease D x y ↔ Smaller D x y := by
  simp only [decrease,Smaller,minimum_eq]

end
end WeakUnits.Cells.Plane.Tiling.Wires
