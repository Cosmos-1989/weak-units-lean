module
public import WeakUnits.YonedaLimit
public import WeakUnits.DensityStep
public import WeakUnits.VertexContraction

@[expose] public section

/-! # Density of the identity functor with arbitrary fixed boundaries -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Boundary
open Pasting (Over)
open Ran (identical localId)
variable {Z : Simp}

def evaluate (A : Boundary P Z) (x : C.Obj) :
    Over.Hom (A.over (identical W) x).limit (A.level x) where
  map := (A.over (identical W) x).underlying.thenMap (Ran.atId P x)
  base t := (t.constant (Bar.String.const (localId W x) _) (Arrow.ident _)).trans
    (Z.ident _)

theorem identity_dense (A : Boundary P Z) (x : C.Obj) :
    A.Dense (identical W) x := by
  refine ⟨A.evaluate x,.of_eq (Over.Hom.ext fun t => (P.ident _).trans ((P.obj x).ident t)),?_⟩
  refine .trans (.of_eq ?_) (.symm (.step ((A.over (identical W) x).homotopy (Ran.terminal W x))))
  apply Over.Hom.ext
  intro n a
  exact Bar.Diagram.Base.Section.ext ((A.evaluate x).base a) (Bar.Cone.ext fun p u =>
    congrArg (P.act p.first.arrow p.first.pos).app
      ((a.cone.natural u (Bar.String.const (localId W x) _) (Arrow.ident _)).trans (P.ident _)))

end Boundary

namespace Rect
noncomputable section

def allContract (C : Cat) : Bar.Contracts (params (Wide.all C)) := by
  let t : Bar.Change (Bar.ident (params (Wide.all C)))
      (Bar.fix _ (K := params (Wide.all C)) C.pt) :=
    ⟨fun x => ⟨C.last x,trivial⟩,fun _ => Subtype.ext ((C.unique _).trans (C.unique _).symm)⟩
  exact ⟨C.pt,.step t.path⟩

def allPoints (S : Shape C) : Points (Ran.identical (Wide.all C)) S :=
  fun i => (allContract C).retract (forgetVertex _ i) (putVertex _ i) (anchor _ i)

end
end Rect

end Positive
end WeakUnits.Theta
