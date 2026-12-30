module
public import WeakUnits.SquareBoundaries

@[expose] public section

/-! # Example 10.2 in the full ordered set of vertical subdivisions -/
namespace WeakUnits.Cells.Plane.SquareExample.Check
open Native Band
noncomputable section
open Panel Tiling
variable {x : Word}

def FixedProducts (x : Word) :=
  (∀ i k, Vt (first k) (middle i k) (upper i) ∧ Vt (middle i k) (last i) (lower k)) ∧
  (∀ k, Vt (first k) (lower k) x) ∧ ∀ i, Vt (upper i) (last i) x

theorem products : FixedProducts word :=
  ⟨fun i k => ⟨upper_product i k,lower_product i k⟩,left,right⟩

theorem unique_word {x y : Word} (h : FixedProducts x) (k : FixedProducts y) : x = y :=
  (h.2.1 false).unique (k.2.1 false)

theorem square :
    ∃ x : Word, FixedProducts x ∧ (∀ y z, ¬ H y z x) ∧
      (∀ a : StringOf x, a.len = 2 ∨ a.len = 3) ∧
      (∀ a b e : StringOf x, ColumnRefines a b → ColumnRefines b e → a = b ∨ b = e) ∧
      ∃ d : Corners x, d.labels ∧ d.edges ∧ Function.Injective d.node ∧
        (∀ f : StringOf x → Int, around d (fun a b => f b - f a) = 0) ∧
        (∃ c, Additive c ∧ around d c = 1) ∧
        ∀ n : Int, Bounds d n ↔ n = 0 :=
  ⟨word,products,fun _ _ h => seamless h,heights,fun _ _ _ => short,points,labels,edges,
    distinct_nodes,closed points,⟨liftCost,additive,once⟩,no_multiple additive once⟩

end
end WeakUnits.Cells.Plane.SquareExample.Check
