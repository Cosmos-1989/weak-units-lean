module
public import WeakUnits.RouteTrimming

@[expose] public section

/-! # Choosing a maximum-depth route with the least exterior unary cost -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

theorem minimize {A : Type} (P : A → Prop) (f : A → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨x,p⟩ := h
  have go (k : Nat) (v : ∃ x, P x ∧ f x = k) :
      ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨x,q,rfl⟩ := v
      by_cases e : ∃ y, P y ∧ f y < f x
      · obtain ⟨y,l,r⟩ := e
        exact ih _ r ⟨y,l,rfl⟩
      exact ⟨x,q,fun y t => Nat.le_of_not_gt (fun v => e ⟨y,t,v⟩)⟩
  exact go _ ⟨x,p,rfl⟩

structure Longest (x : Tile G) (l : List (Sigma G)) : Prop where
  path : Path D x l
  max : ∀ ⦃m⦄, Path D x m → depth D m ≤ depth D l

structure Best (x : Tile G) (l : List (Sigma G)) : Prop extends Longest D x l where
  min : ∀ ⦃m⦄, Longest D x m → cost D l ≤ cost D m

theorem exists_longest (x : Tile G) : ∃ l, Longest D x l := by
  obtain ⟨l,r⟩ := first D x
  obtain ⟨a,p,q⟩ := minimize (Path D x) (fun m => number D x - depth D m) ⟨l,0,0,r⟩
  refine ⟨a,p,?_⟩
  intro m h
  have j : number D x - depth D a ≤ number D x - depth D m := q m h
  have := p.bound_depth
  have := h.bound_depth
  omega

theorem exists_best (x : Tile G) : ∃ l, Best D x l := by
  obtain ⟨l,p,q⟩ := minimize (Longest D x) (cost D) (exists_longest D x)
  exact ⟨l,p,fun _ => q _⟩

def chosen (x : Tile G) := (exists_best D x).choose

theorem best (x : Tile G) : Best D x (chosen D x) := (exists_best D x).choose_spec

def height (x : Tile G) := depth D (chosen D x)
def price (x : Tile G) := if number D x = 0 then 0 else cost D (chosen D x)

theorem height_pos (h : 0 < number D x) : 0 < height D x := by
  obtain ⟨i,j,l,p,q⟩ := reaches D (branches D G) h
  exact Nat.lt_of_lt_of_le q ((best D x).max ⟨i,j,p⟩)

theorem multiple_height (h : Panel.Seamless x) (k : 2 ≤ number D x) : 2 ≤ height D x := by
  obtain ⟨i,j,l,p,q⟩ := two_branches D x h k
  exact Nat.le_trans q ((best D x).max ⟨i,j,p⟩)

theorem height_le (p : Subword x y) : height D x ≤ height D y := by
  obtain ⟨_,h,g⟩ := extend p (best D x).path
  exact Nat.le_trans g ((best D y).max h)

theorem price_le (h : 0 < number D x) (p : Path D x l) (v : height D x ≤ depth D l) :
    price D x ≤ cost D l := by
  rw [price,ite_eq_right (Nat.ne_of_gt h)]
  exact (best D x).min ⟨p,fun _ q => Nat.le_trans ((best D x).max q) v⟩

end Paths

end
end WeakUnits.Cells.Plane
