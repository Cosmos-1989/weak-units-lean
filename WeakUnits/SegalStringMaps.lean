module
public import WeakUnits.SegalStringLocalization

@[expose] public section

/-! # Detection by the object space and the actual hom maps on pairs of vertices -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

variable {P : Inner C}

theorem bundle_edge_test (s : IsBundle P M) (t : IsBundle P N) (f : M.Hom N) :
    Family.Weak f ↔ HEquiv f.base ∧
      ∀ (z : Points (Bundle.objects M) 1 0) x, HEquiv (f.atVertex (1,x) z) := by
  rw [Bundle.weak_iff]
  apply and_congr_right
  intro _
  exact ⟨fun h z x => h z x,fun h =>
    Rows.Mor.Weak.of_edges ((Rows.algebra_iff _ _).mp s).1
      ((Rows.algebra_iff _ _).mp t).1 h⟩

theorem algebra_edge_test (s : IsAlgebra P A) (t : IsAlgebra P B) (f : A.Hom B) :
    Labels.System.Weak f ↔ HEquiv f.base ∧
      ∀ (z : Points (Diagram.objects A) 1 0) x, HEquiv (f.val.val (Diagram.cell A z x)) := by
  rw [Diagram.vertex_test]
  apply and_congr_right
  intro _
  exact ⟨fun h z x => h z x,fun h =>
    Rows.Mor.Weak.of_edges ((Rows.algebra_iff _ _).mp (s 0)).1
      ((Rows.algebra_iff _ _).mp (t 0)).1 h⟩

theorem total_kan (M : Bundle C) (i : (delta C).Obj) : KanObject (M.space.obj i) :=
  KanFibration.domain (M.kan i) (power_kan M.parameter i.1)

end
end WeakUnits.Theta.Positive.Rect.Algebra
