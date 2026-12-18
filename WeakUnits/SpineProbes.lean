module
public import WeakUnits.ColumnIntersections

@[expose] public section

/-! # Evaluation on the individual vertices and columns of a positive spine -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Probes.Spine
open Boundary
open Pasting.Over.Fields (Record)
variable {S B : Shape C} {E : Space W.step}

abbrev Face (S : Shape C) := Fin (S.len+1) ⊕ Fin S.len

def cut (S : Shape C) : Face S → Shape C
  | .inl _ => pt C
  | .inr i => susp (S.slot i)

def part (S : Shape C) : ∀ i, Hom (cut S i) S
  | .inl i => vertex S i.val (Nat.le_of_lt_succ i.isLt)
  | .inr j => column S j

theorem member (W : Wide C) (S : Shape C) : ∀ i, W.step.has (part S i)
  | .inl _ => vertex_mem _ _ _
  | .inr _ => column_mem _ _ _

abbrev Bars (E : Space W.step) (S : Shape C) := ((Ran.ground E).spans S).space

def item (E : Space W.step) (S : Shape C) : ∀ i, Map (Bars E S) (E.obj (cut S i))
  | .inl i => ⟨fun t => t.key.item i,fun _ _ => rfl⟩
  | .inr j => ⟨fun t => t.item j,fun _ _ => rfl⟩

theorem joint (s t : (Bars E S).obj n)
    (h : ∀ i, (item E S i).app s = (item E S i).app t) : s = t :=
  Record.ext (Record.ext rfl (fun i => h (.inl i))) (fun j => h (.inr j))

def place (g : Hom (pt C) S) : Fin (S.len+1) :=
  ⟨g.outer.first,Nat.lt_succ_of_le (g.outer.bound _ _)⟩

theorem read_vertex (z : (Bars E S).obj n) (i : Face S)
    (g : Hom (pt C) (cut S i)) (l : W.step.has g) :
    (E.act g l).app ((item E S i).app z) = z.key.item (place (mul g (part S i))) := by
  cases i with
  | inl i =>
    obtain rfl : g = unit (pt C) := point_one (Nat.eq_zero_of_le_zero (g.outer.bound _ _))
    exact E.ident _
  | inr j =>
    have c : g.outer.first ≤ 1 := g.outer.bound _ _
    rcases Nat.eq_zero_or_pos g.outer.first with e | e
    · obtain rfl : g = Strings.source (S.slot j) := point_one e
      exact congrArg (fun p => Boundary.Pair.left p) (z.fits j)
    have v : g.outer.first = 1 := Nat.le_antisymm c e
    obtain rfl : g = target (S.slot j) := point_one v
    exact congrArg (fun p => Boundary.Pair.right p) (z.fits j)

end Probes.Spine
end

end Positive
end WeakUnits.Theta
