module
public import WeakUnits.StringComparison

@[expose] public section

/-! # Compatibility of the two evaluations with consecutive subintervals -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Unital.Extension (fromPoint)
open Unital.Extension.Pin (unitStep)
open Pasting (StringDiagram)

open Unital.Extension (node face)
open Unital.Extension.Pin (strings)

open Support.Ordinal
variable {u : Arrow a b}

theorem uniform_point (f : C.hom s t) (z : (R.obj (0,t)).obj n) :
    (overObject O s).inv.app ((act R (Arrow.ident _) (Increasing.ident _) f).app z) =
      (overObject O t).inv.app z :=
  congrArg ((small O (b := 0) (Nat.zero_le _) C.pt).seq (O.iso C.pt)).inv.app (O.comm f z)

theorem read_pt (h : Increasing u) (f : C.hom s t) (i : Fin (a+1)) (j : Fin (b+1))
    (w : atV u i = j) (z : (R.obj (b,t)).obj n) :
    (overObject O s).inv.app ((vread R s i).app ((act R u h f).app z)) =
      (overObject O t).inv.app ((vread R t j).app z) := by
  subst j
  refine (congrArg (overObject O s).inv.app ?_).trans (uniform_point O f _)
  exact (act_comp R (u := Arrow.pick i) (Increasing.of_hits fun i => Fin.elim0 i) h (C.unit _) f z).trans
    ((congrArg (fun g => (act R (Arrow.pick (atV u i))
      (Increasing.of_hits fun i => Fin.elim0 i) g).app z) ((C.left f).trans (C.right f).symm)).trans
        (act_comp R (v := Arrow.pick (atV u i)) (Increasing.ident 0)
          (Increasing.of_hits fun i => Fin.elim0 i) f (C.unit t) z).symm)

theorem step_cross (e : Inert u) {i : Fin a} {j : Fin b} (w : Cross u i j) :
    (unitStep i).val.comp u = (unitStep j).val := by
  apply arrow_ext
  · exact (e _ _).trans (pos e w).symm
  exact (e _ _).trans ((Nat.add_assoc _ _ _).symm.trans (congrArg Nat.succ (pos e w).symm))

theorem uniform_edge (f : C.hom s t) (z : (R.obj (1,t)).obj n) :
    (overArrow O s).inv.app ((act R (Arrow.ident _) (Increasing.ident _) f).app z) =
      ((extended R).act (up f) (up_mem trivial)).app ((overArrow O t).inv.app z) := by
  apply (overArrow O s).one _
  let h : (lattice C).has (x := (1,s)) (y := (1,t)) (Arrow.ident 1,f) :=
    ⟨Increasing.ident _,trivial⟩
  exact ((overArrow O s).right _).trans
    (((ε R).natural _ h _).trans
      (congrArg (act R (Arrow.ident _) (Increasing.ident _) f).app ((overArrow O t).right z))).symm

theorem read_edge (h : Increasing u) (f : C.hom s t) (e : Inert u)
    {i : Fin a} {j : Fin b} (w : Cross u i j) (z : (R.obj (b,t)).obj n) :
    (overArrow O s).inv.app ((eread R s i).app ((act R u h f).app z)) =
      ((extended R).act (up f) (up_mem trivial)).app
        ((overArrow O t).inv.app ((eread R t j).app z)) := by
  refine (congrArg (overArrow O s).inv.app ?_).trans (uniform_edge O f _)
  refine (act_comp R (unitStep i).property h (C.unit _) f z).trans
    (Eq.trans ?_ (act_comp R (Increasing.ident 1) (unitStep j).property f (C.unit _) z).symm)
  have k {p q : Arrow 1 b} {g l : C.hom s t} (h : Increasing p) (u : Increasing q)
      (a : p = q) (d : g = l) : (act R p h g).app z = (act R q u l).app z := by subst q g; rfl
  exact k _ _ (step_cross e w) ((C.left f).trans (C.right f).symm)
end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
