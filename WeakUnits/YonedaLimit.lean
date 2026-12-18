module
public import WeakUnits.CoherentRestriction

@[expose] public section

/-! # Homotopy right extension along the identity and evaluation on its terminal slice object -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

abbrev OverId (W : Wide C) (x : C.Obj) := Slice.cat (identical W) x

def localId (W : Wide C) (x : C.Obj) : (OverId W x).Obj :=
  ⟨x,C.unit x,W.unit x⟩

def apex (W : Wide C) (x : C.Obj) : Ordinary.Fun (OverId W x) (OverId W x) where
  obj _ := localId W x
  map _ := Slice.unit _
  one _ := rfl
  mul _ _ := (OverId W x).left _ |>.symm

def terminal (W : Wide C) (x : C.Obj) : Bar.Change (Bar.ident _) (apex W x) where
  val a := ⟨a.arrow,a.pos,C.right _⟩
  natural f := Slice.To.ext (f.comm.trans (C.right _).symm)

def atId (P : Space W) (x : C.Obj) : Map ((extend (identical W) P).obj x) (P.obj x) where
  app a := a.val (Bar.String.const (localId W x) _) (Arrow.ident _)
  natural u a := ((a.natural u (Bar.String.const (localId W x) _) (Arrow.ident _)).trans
    (P.ident _)).symm

theorem unit_id (P : Space W) : Mor.Weak (unit (identical W) P) := by
  intro x
  refine ⟨atId P x,.of_eq (Pasting.Map.ext fun t => (P.ident _).trans ((P.obj x).ident t)),?_⟩
  refine .trans (.of_eq ?_) (.symm (.step ((terminal W x).homotopy (value (identical W) P x))))
  exact Pasting.Map.ext fun a => Bar.Cone.ext fun p u =>
    congrArg (P.act p.first.arrow p.first.pos).app
      ((a.natural u (Bar.String.const (localId W x) _) (Arrow.ident _)).trans (P.ident _))

def replace (P : Space W) : Space W := extend (identical W) P
def eta (P : Space W) : Mor P (replace P) := unit (identical W) P

theorem replaced (k : ∀ x, Pasting.KanObject (P.obj x)) : Fibrant (replace P) :=
  fibrant _ k

theorem inclusion (P : Space W) {Q : Space W} (h : Fibrant Q)
    (k : ∀ x, Pasting.KanObject (Q.obj x)) : Pasting.HEquiv (asDerived P Q) :=
  coherent_equiv _ P (unit_id Q) h k


end Ran
end Positive
end WeakUnits.Theta
