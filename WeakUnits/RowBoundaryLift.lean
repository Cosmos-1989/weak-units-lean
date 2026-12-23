module
public import WeakUnits.RowProbe

@[expose] public section

/-! # The outer vertex map has the inner injective lifting property -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)

namespace Tuple
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Pasting (discrete)
open Cartesian (prod)
variable {Y Z : Pre (delta C)} {A B L : Pre C} {a b d : Nat}

abbrev atVertex (Y : Pre (delta C)) (j : Fin (a+1)) := move Y (Arrow.pick j)

def listMap (p : ∀ _ : Fin (a+1), Transform B (lane Y 0)) :
    Transform (prod (vertices C a) (lift B)) Y where
  val x :=
    { app := fun z => ((expand (p z.1)).val x).app (Arrow.drop _,z.2)
      natural := fun u z => ((expand (p z.1)).val x).natural u (Arrow.drop _,z.2) }
  natural f z := (expand (p z.1)).natural f (Arrow.drop _,z.2)

theorem fits {p : Transform A (lane Y a)}
    {q : ∀ _ : Fin (a+1), Transform B (lane Y 0)} {f : Transform A B}
    (e : ∀ j, f.thenMap (q j) = p.thenMap (atVertex Y j)) :
    Cartesian.Matches (nodes C a) (liftMap f) (listMap q) (expand p) := by
  rintro ⟨b,x⟩ n j z
  exact (congrArg ((move Y (Arrow.drop b)).val x).app
    (congrArg (fun h => (Transform.val h x).app z) (e j))).trans
      (congrArg (fun h => (Transform.val h x).app ((p.val x).app z))
        (move_comp Y (Arrow.drop b) (Arrow.pick j)))

theorem read_back (g : Transform (prod (level C a) (lift B)) Y)
    (x : C.Obj) (j : Fin (a+1)) (z : (B.obj x).obj n) :
    ((atVertex Y j).val x).app (((reduce g).val x).app z) =
      (g.val (0,x)).app (Arrow.pick j,z) := by
  refine (g.natural (x := (0,x)) (y := (a,x)) (Arrow.pick j,C.unit x)
    (Arrow.ident a,z)).symm.trans ?_
  exact congrArg (g.val (0,x)).app (Prod.ext rfl (B.ident z))

theorem lift_nodes (k : InjectiveFibrant Y) (f : Transform A B) (h : SmallObject.Mono f)
    (v : ∀ t, VerticalTest (f.val t)) (p : Transform A (lane Y a))
    (q : ∀ _ : Fin (a+1), Transform B (lane Y 0))
    (e : ∀ j, f.thenMap (q j) = p.thenMap (atVertex Y j)) :
    ∃ g : Transform B (lane Y a), f.thenMap g = p ∧ ∀ j, g.thenMap (atVertex Y j) = q j := by
  obtain ⟨g,l,r⟩ := Cartesian.extend (nodes_mono C a) (fun t => h t.2)
    (fits e) k (fun t => v t.2)
  refine ⟨reduce g,?_,?_⟩
  · apply Transform.ext
    intro x n z
    exact (congrArg (fun b => (Transform.val b (a,x)).app (m := n) (Arrow.ident a,z)) r).trans
      (Y.ident (x := (a,x)) _)
  intro j
  apply Transform.ext
  intro x n z
  exact (read_back g x j z).trans
    ((congrArg (fun b => (Transform.val b (0,x)).app (m := n) (j,z)) l).trans
      ((congrArg (fun u => ((move Y u).val x).app (((q j).val x).app z))
        Arrow.zero).trans (Y.ident (x := (0,x)) _)))

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
