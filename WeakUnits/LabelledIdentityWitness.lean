module
public import WeakUnits.AlgebraDwyerKan

@[expose] public section

/-! # Identity witnesses from the nullary Segal comparison -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace Rows
variable {I : Type} {R : Rows C I}

theorem reflexive (h : R.Segal) (a : I) : R.Related a a := by
  let z := singleObject a
  have e : z ∘ atV (Arrow.drop 3) = alternating a a := (Bundle.constant_alternating a).symm
  apply (test_iff _ _ _ (l := rfl) (h := rfl) e).mp
  obtain ⟨g,_,_⟩ := h z C.pt
  let t : (R.space z).obj 0 := g.app (fun i => Fin.elim0 i)
  let w := ((R.res (Arrow.drop 3) z).val C.pt).app t
  have v (u : Arrow 1 3) : R.CompositeUnit u (z ∘ atV (Arrow.drop 3)) a rfl w := by
    have s : (R.sideAt u _ a rfl).app w = (R.units a).app t :=
      SmallObject.apply_eq (R.comp u (Arrow.drop 3) z) t
    unfold CompositeUnit
    rw [s]
    exact (R.units a).sat _
  exact ⟨w,v left,v right⟩

end Rows
namespace Diagram
variable {P : Inner C}

theorem identity_witness (s : IsAlgebra P A) (x : Obj A) : Equivalent A x x :=
  Rows.reflexive ((Rows.algebra_iff _ _).mp (s 0)).1 x

theorem weak_dk (s : IsAlgebra P B) {f : A.Hom B} (h : Labels.System.Weak f) : DK f := by
  refine ⟨?_,fun z => weak_iff_at f h z⟩
  intro y
  obtain ⟨x,l⟩ := h.1.onto y
  exact ⟨x,(equivalent_path B l (y := y) rfl).mpr (identity_witness s y)⟩

end Diagram

end
end WeakUnits.Theta.Positive.Rect.Algebra
