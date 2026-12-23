module
public import WeakUnits.FixedRowLabels

@[expose] public section

/-! # Uniqueness over block restrictions and rigidity of the strict right extension -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

open Unital.Extension (atPoint fromPoint node pointed by_comp)
open Ran.Strict (lift right one restrictTo)
variable {P : Space (Unital.outer C)}

theorem terminal (z : (centre R).obj n) : (constant R C.pt).app z = z :=
  (congrArg (fun f => (act R (Arrow.ident 0) (Increasing.ident _) f).app z)
    (C.unique (C.unit C.pt)).symm).trans (R.ident z)

theorem corner (z : ((obj R).obj (0,C.pt)).obj n) : z.fst = z.snd 0 :=
  (zero (R := R) (t := C.pt) 0 z.fst).symm.trans
    ((congrFun z.meet 0).trans (terminal _))

theorem forget_decorate (f : Mor (restrictRows P) (obj R)) :
    decorate (f.seq (forget R)) = f := by
  apply Mor.ext
  rintro ⟨a,t⟩ n z
  refine Pasting.Fork.Pair.ext rfl ?_
  funext i
  let g := name f (a := a) (t := t) z i
  exact (corner g).trans (congrArg (fun u : ((obj R).obj (0,t)).obj n => u.snd 0)
    (face_name f z i).symm)

theorem forget_one {f g : Mor (restrictRows P) (obj R)}
    (h : f.seq (forget R) = g.seq (forget R)) : f = g :=
  (forget_decorate f).symm.trans ((congrArg (fun l => decorate l) h).trans (forget_decorate g))

def forward (R : Space (lattice C)) : Mor (extended R) (extended (obj R)) :=
  extend _ (decorate (ε R))

def back (R : Space (lattice C)) : Mor (extended (obj R)) (extended R) :=
  extend _ ((ε (obj R)).seq (forget R))

theorem to_label (R : Space (lattice C)) :
    ((forward R).pull (index C)).seq (ε (obj R)) = decorate (ε R) :=
  counit _ _

theorem from_label (R : Space (lattice C)) :
    ((back R).pull (index C)).seq (ε R) = (ε (obj R)).seq (forget R) :=
  counit _ _

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
