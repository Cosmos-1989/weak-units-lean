module
public import WeakUnits.MarkedLoops
public import WeakUnits.ProbeFibration
public import WeakUnits.FibrationCancellation

@[expose] public section

/-! # Disjointness of the positive representables of the repeat blocks -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

theorem cancel_horizontal (u : Hom (horizontal C m) S) (h : Increasing u.outer)
    (f g : Hom D (horizontal C m)) (e : mul f u = mul g u) : f = g := by
  apply horizontal_ext
  apply Arrow.ext
  intro j b
  exact h.mono (hi := f.outer.bound j b) (hj := g.outer.bound j b)
    (congrArg (fun r => r.outer.atV j b) e)

theorem block_obs (x : Vtx S.len → Nat) (i : Vtx S.len) (f : Hom D (horizontal C (x i))) :
    atVertex (Blocks.collapse x) (atVertex (mul f (insert S x i)).outer 0) = i := by
  change atVertex (Blocks.collapse x) (atVertex (insert S x i).outer (atVertex f.outer 0)) = _
  erw [insert_outer]
  exact Blocks.block _ i _

theorem disjoint (S : Shape C) (x : Vtx S.len → Nat) :
    @Probes.Disjoint (wreath C) (Blocks.cell S x) (outer C) (Vtx S.len) (fun i => horizontal C (x i))
      (insert S x) := by
  rintro D ⟨i,f,h⟩ ⟨j,g,l⟩ e
  have a : i = j := (block_obs x i f).symm.trans
    ((congrArg (fun t : Hom D (Blocks.cell S x) =>
      atVertex (Blocks.collapse x) (atVertex t.outer 0)) e).trans (block_obs x j g))
  subst j
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (cancel_horizontal _ (insert_inc S x i) f g e)))

def all (P : Space (outer C)) (S : Shape C) (x : Vtx S.len → Nat) :=
  @Probes.restrictAll (wreath C) (Blocks.cell S x) (outer C) (Vtx S.len) (fun i => horizontal C (x i)) P
    (insert S x) (fun i => bright (insert_inc S x i))

theorem project_kan (k : Fibrant P) (S : Shape C) (x : Vtx S.len → Nat) :
    KanFibration ((projection A S).val x) := by
  have p : KanFibration (all P S x) :=
    Probes.fibration _ (fun i => bright (insert_inc S x i)) k (disjoint S x)
  let q := Pasting.Families.map (fun i => (allMarked A (x i)).incl)
  apply KanFibration.remove q (fun _ _ _ e => funext fun i => Subtype.ext (congrFun e i))
  intro Z U V a w
  exact Pasting.ComponentsOf.fibration (closed A (Blocks.entry S x)) p a w

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
