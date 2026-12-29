module
public import WeakUnits.ConsecutiveEdgeTest
public import WeakUnits.StringFibreIdentification
public import WeakUnits.StringVertexTest

@[expose] public section

/-! # Segal systems with a specified homotopy invariant condition on the inner hom objects -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

/-- A test on the inner category presented by a pointwise Kan presheaf. -/
structure Inner (C : Cat) where
  holds : Pre C → Prop
  respect : ∀ {X Y : Pre C}, (∀ x, KanObject (X.obj x)) → (∀ x, KanObject (Y.obj x)) →
    ∀ f : Transform X Y, (∀ x, HEquiv (f.val x)) → (holds X ↔ holds Y)

namespace Rows
variable {I J : Type} {D : Rows C I} {E : Rows C J} {r : I → J}

def Test (D : Rows C I) (P : Inner C) (z : Verts I n) :=
  D.SegalAt z ∧ (n = 1 → P.holds (D.obj z))

def Algebra (D : Rows C I) (P : Inner C) := ∀ {n} (z : Verts I n), D.Test P z

theorem algebra_iff (D : Rows C I) (P : Inner C) :
    D.Algebra P ↔ D.Segal ∧ ∀ z : Verts I 1, P.holds (D.obj z) := by
  constructor
  · intro h
    exact ⟨fun z => (h z).1,fun z => (h z).2 rfl⟩
  · rintro ⟨a,b⟩ n z
    refine ⟨a z,?_⟩
    rintro rfl
    exact b z

theorem Mor.Weak.test {f : Mor D E r} (h : f.Weak) (P : Inner C) (z : Verts I n) :
    D.Test P z ↔ E.Test P (r ∘ z) :=
  and_congr (h.segalAt z) (imp_congr_right fun _ =>
    P.respect (D.kan _) (E.kan _) (f.val z) (h z))

end Rows

def IsBundle (P : Inner C) (M : Bundle C) := (Bundle.rows M).Algebra P
def IsAlgebra (P : Inner C) (A : Diagram C) := ∀ k, (Diagram.rows A k).Algebra P

variable (P : Inner C)

theorem check_vertices (A : Diagram C) :
    IsAlgebra P A ↔ (Diagram.rows A 0).Algebra P :=
  ⟨fun h => h 0,fun h k {_} z =>
    (Rows.Mor.Weak.test (f := Diagram.restrict A (Arrow.pick (n := k) 0))
      (Diagram.restrict_weak _ _) P z).mpr (h _)⟩

theorem check_fibres (M : Bundle C) :
    IsAlgebra P ((sections C).obj M) ↔ IsBundle P M := by
  apply (check_vertices P _).trans
  exact ⟨fun h {_} z => (Rows.Mor.Weak.test (f := Bundle.evaluate M) (Bundle.evaluate_weak M) P z).mp (h z),
    fun h {_} z => (Rows.Mor.Weak.test (f := Bundle.evaluate M) (Bundle.evaluate_weak M) P z).mpr (h z)⟩

end
end WeakUnits.Theta.Positive.Rect.Algebra
