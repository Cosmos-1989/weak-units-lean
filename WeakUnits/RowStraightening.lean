module
public import WeakUnits.RowVertices

@[expose] public section

/-! # Replacing the degree-zero row by its value at the terminal object -/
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

namespace Fixed

open Unital.Ordinal (atVertex)
variable {R Q : Space (lattice C)}

abbrev row (R : Space (lattice C)) (a : Nat) (t : C.Obj) :=
  Pasting.Fork.obj (vertices R a t) (labels R a t)

theorem vertex_act {u : Arrow a b} (p : Increasing u) (f : C.hom s t)
    (z : (R.obj (b,t)).obj n) (i : Fin (a+1)) :
    (vread R s i).app ((act R u p f).app z) =
      (act R (Arrow.ident 0) (Increasing.ident _) f).app ((vread R t (atVertex u i)).app z) := by
  refine (act_comp R (u := Arrow.pick i) (Increasing.of_hits fun i => Fin.elim0 i) p
    (C.unit _) f z).trans (Eq.trans ?_ (act_comp R (u := Arrow.ident 0)
      (Increasing.ident _) (v := Arrow.pick (atVertex u i)) (Increasing.of_hits fun i => Fin.elim0 i)
      f (C.unit _) z).symm)
  exact congrArg (fun g => (act R (Arrow.pick (atVertex u i))
    (Increasing.of_hits fun i => Fin.elim0 i) g).app z) ((C.left f).trans (C.right f).symm)

def move (R : Space (lattice C)) {u : Arrow a b} (p : Increasing u) (f : C.hom s t) :
    Map (row R b t) (row R a s) where
  app z := ⟨(act R u p f).app z.fst,fun i => z.snd (atVertex u i),funext fun i =>
    (vertex_act p f z.fst i).trans ((congrArg (act R (Arrow.ident 0) (Increasing.ident _) f).app
      (congrFun z.meet _)).trans (constant_compat f _))⟩
  natural u z := Pasting.Fork.Pair.ext ((act R _ p f).natural u z.fst) rfl

def obj (R : Space (lattice C)) : Space (lattice C) where
  obj x := row R x.1 x.2
  act f h := move R h.1 f.2
  ident z := Pasting.Fork.Pair.ext (R.ident z.fst) rfl
  comp f g h l z := Pasting.Fork.Pair.ext (R.comp f g h l z.fst) rfl

def forget (R : Space (lattice C)) : Mor (obj R) R where
  val _ := Pasting.Fork.first _ _
  natural _ _ _ := rfl

theorem zero (i : Fin 1) (z : (R.obj (0,t)).obj n) :
    (vread R t i).app z = z := by
  refine (Probes.action_eq R (x := (0,t)) (y := (0,t))
    (f := atObject 0 t i) ⟨Increasing.of_hits fun j => Fin.elim0 j,trivial⟩
    ((lattice C).unit _) ?_ z).trans (R.ident z)
  exact Prod.ext (Arrow.ext fun j h =>
    Nat.le_antisymm (Nat.le_trans (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _))
      (Nat.le_trans h (Nat.zero_le _))) rfl

def objects (R : Space (lattice C)) : Objects (obj R) (centre R) where
  iso t :=
    { to := ⟨fun v => v.snd 0,fun _ _ => rfl⟩
      inv := ⟨fun v => ⟨(constant R t).app v,fun _ => v,funext fun i => zero (R := R) (t := t) i _⟩,
        fun u v => Pasting.Fork.Pair.ext ((constant R t).natural u v) rfl⟩
      left v := Pasting.Fork.Pair.ext ((congrFun v.meet 0).symm.trans (zero (R := R) (t := t) 0 v.fst))
        (funext fun i => congrArg v.snd (Subsingleton.elim (α := Fin 1) _ i))
      right _ := rfl }
  comm _ _ := rfl

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
