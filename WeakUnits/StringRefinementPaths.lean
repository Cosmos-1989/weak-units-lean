module
public import WeakUnits.SubstituteStrings

@[expose] public section

/-! # A finite sequence of common refinements of order-preserving string maps -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
def Ordered (u : StringOf x → StringOf r) :=
  ∀ ⦃a b⦄, ColumnRefines a b → ColumnRefines (u a) (u b)

/-- Each step uses one common refinement, varying monotonically with
the input string. On nerves it gives a homotopy with two segments. -/
inductive Steps (x : Tile G) (r : Tile K) :
    Nat → (StringOf x → StringOf r) → (StringOf x → StringOf r) → Prop
  | same (u) : Ordered u → Steps x r 0 u u
  | via {n u v w} (h) : Ordered u → Ordered h →
      (∀ a, ColumnRefines (u a) (h a)) → (∀ a, ColumnRefines (v a) (h a)) →
      Steps x r n v w → Steps x r (n+1) u w

theorem Steps.ordered {u v : StringOf x → StringOf r} (p : Steps x r n u v) :
    Ordered u ∧ Ordered v := by
  induction p with
  | same _ v => exact ⟨v,v⟩
  | via _ l _ _ _ _ k => exact ⟨l,k.2⟩

open Stage Interval
variable (s : Slide f x)

def windowMap (w : Window) (d : StringOf x) : StringOf (f.act x) :=
  line ((Division.sweep s w).obj (asDivision d))

theorem ordered_window (w : Window) : Ordered (windowMap s w) :=
  fun {_ _} p => (line_refines _ _).mpr
    ((Division.sweep s w).map ⟨asDivision_refines p⟩).down

theorem window_change {w v : Window} (p : Window.Sub w v) (a : StringOf x) :
    ColumnRefines (windowMap s w a) (windowMap s v a) :=
  (line_refines _ _).mpr ((Division.sweep_change s p).val (asDivision a)).down

theorem window_start :
    windowMap s (Window.point (area x)) = replace f (x := x) := by
  funext a
  unfold windowMap
  rw [Division.sweep_start,line_replace,roundtrip]

end
end WeakUnits.Cells.Plane.Tiling
