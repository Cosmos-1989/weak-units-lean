module
public import WeakUnits.SegalReplacement
public import WeakUnits.RelativeFibreTest

@[expose] public section

/-! # Vertex maps of rectangular rows and the homotopy constancy condition -/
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

def vertices (R : Space (lattice C)) (a : Nat) (t : C.Obj) :
    Map (R.obj (a,t)) (Pasting.Families.pi (fun _ : Fin (a+1) => R.obj (0,t))) :=
  ⟨fun v i => (vread R t i).app v,fun u v => funext fun i => (vread R _ i).natural u v⟩

def atObject (a : Nat) (t : C.Obj) (i : Fin (a+1)) : (delta C).hom (0,t) (a,t) :=
  (Arrow.pick i,C.unit t)

theorem disjoint (a : Nat) (t : C.Obj) :
    @Probes.Disjoint (delta C) (a,t) (lattice C) (Fin (a+1)) (fun _ => (0,t)) (atObject a t) := by
  rintro ⟨b,s⟩ ⟨i,⟨p,f⟩,h⟩ ⟨j,⟨q,g⟩,l⟩ e
  have v : i = j := Fin.ext (congrArg (fun u : (delta C).hom (b,s) (a,t) =>
    u.1.atV 0 (Nat.zero_le _)) e)
  subst j
  have w : C.mul f (C.unit t) = C.mul g (C.unit t) := congrArg Prod.snd e
  have xy : p = q := Arrow.ext fun i u => Nat.le_antisymm
    (Nat.le_trans (p.bound i u) (Nat.zero_le _)) (Nat.le_trans (q.bound i u) (Nat.zero_le _))
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext xy ((C.right f).symm.trans (w.trans (C.right g))))))

theorem vertices_kan (k : Fibrant R) (a : Nat) (t : C.Obj) : KanFibration (vertices R a t) :=
  @Probes.fibration (delta C) (a,t) (lattice C) R (Fin (a+1)) (fun _ => (0,t))
    (atObject a t) (fun _ => ⟨Increasing.of_hits fun i => Fin.elim0 i,trivial⟩) k (disjoint a t)

abbrev centre (R : Space (lattice C)) := R.obj (0,C.pt)

def constant (R : Space (lattice C)) (t : C.Obj) : Map (centre R) (R.obj (0,t)) :=
  act R (Arrow.ident _) (Increasing.ident _) (C.last t)

def Globular (R : Space (lattice C)) := ∀ t, HEquiv (constant R t)

def labels (R : Space (lattice C)) (a : Nat) (t : C.Obj) :
    Map (Pasting.Families.pi (fun _ : Fin (a+1) => centre R)) (Pasting.Families.pi (fun _ : Fin (a+1) => R.obj (0,t))) :=
  Pasting.Families.map (fun _ => constant R t)

theorem constant_compat (f : C.hom s t) (z : (centre R).obj n) :
    (act R (Arrow.ident 0) (Increasing.ident _) f).app ((constant R t).app z) =
      (constant R s).app z :=
  (act_comp R (Increasing.ident 0) (Increasing.ident 0) f (C.last t) z).trans
    (congrArg (fun v => (act R (Arrow.ident 0) (Increasing.ident _) v).app z) (C.unique _))

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
