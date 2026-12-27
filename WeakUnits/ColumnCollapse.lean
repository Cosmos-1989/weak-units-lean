module
public import WeakUnits.FreeBases

@[expose] public section

/-! # At each slot a collapsed string is empty or labelled by its entire composite -/

namespace WeakUnits
open Theta Collapse Interval Stack Rewriting Strict3 Cube CutMaps Cutting Join
noncomputable section

namespace Interval.Column
variable {C : Type} {A : Category C} {a b : C}

def Replaced (p : Column A a) (q : Column A b) :=
  q.n = min p.n 1 ∧ q.path.total = p.path.total ∧ ∀ i, q.path.edge i = p.path.total

theorem edge_of_short {n : Nat} (p : Chain A n) (h : n ≤ 1) (i : Fin n) :
    p.edge i = p.total := by
  have hn : n = 1 := by have := i.isLt; omega
  subst n
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem replaced (L : Length A) (p q : Column A a) (h : q.n ≤ 1) :
    p.Replaced q := by
  have w := q.total.trans p.total.symm
  have u := L.empty_iff p.path p.pos
  have v := L.empty_iff q.path q.pos
  rw [w] at v
  exact ⟨by omega,w,fun i => (edge_of_short _ h i).trans w⟩

end Interval.Column

namespace Cutting.Assembly
open Interval Words
variable {C G : Type} {M : Model G C} {K : Book M} {a : C} {B : Thin}
    {S : Allocation B} (U : Assembly K a S) {A : Category C} {b c : B.Obj}

def Collapsed (p : U.Entries A b) (q : U.Entries A c) :=
  ∃ e : b = c, ∀ i, (p i).Replaced (q (e ▸ i))

theorem contracted (L : Length A) (p : U.Entries A b) (q : U.Entries A c)
    (e : b = c) (h : ∀ j, (q j).n ≤ 1) : U.Collapsed p q := by
  subst c
  exact ⟨rfl,fun i => Column.replaced L _ _ (h i)⟩

theorem Collapsed.short {U : Assembly K a S} {p : U.Entries A b} {q : U.Entries A c}
    (h : U.Collapsed p q) : ∀ i, (q i).n ≤ 1 := by
  obtain ⟨rfl,u⟩ := h
  intro i
  exact Nat.le_trans (Nat.le_of_eq (u i).1) (Nat.min_le_right _ _)

end Cutting.Assembly

end
end WeakUnits
