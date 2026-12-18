module
public import WeakUnits.BlockShapes

@[expose] public section

/-! # Restriction to standard blocks does not change the homotopy limit -/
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
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Repetition (Term CatAt shape arrow leg top)
variable {S : Shape C} {a b : Term S} {x y z : Vtx S.len → Nat}

def normalize (S : Shape C) : Ordinary.Fun (CatAt S) (cat (Vtx S.len)) where
  obj a := uniform S.len a.src.len
  map f := repeatAt S.len ⟨(leg f).outer,f.mem.1⟩
  one _ := rfl
  mul _ _ := rfl

def old (a : Term S) : a.To (entry S ((normalize S).obj a)) :=
  (lifts a _ (embed_inc a.arrow.outer) (embed_over _)).choose

theorem old_outer (a : Term S) : (leg (old a)).outer = embedAt a.arrow.outer :=
  (lifts a _ (embed_inc a.arrow.outer) (embed_over _)).choose_spec

theorem commutes (f : a.To b) : f.mul (old b) = (old a).mul (grow S ((normalize S).map f)) := by
  apply ext
  change (leg f).outer.comp (leg (old b)).outer =
    (leg (old a)).outer.comp (leg (grow S ((normalize S).map f))).outer
  erw [old_outer,old_outer,outer_grow S ((normalize S).map f)]
  exact embed_nat ⟨(leg f).outer,f.mem.1⟩ (congrArg Hom.outer f.comm)

def onTerms (S : Shape C) :
    Change (Bar.ident (CatAt S)) (Bar.seq (normalize S) (includeBlocks S)) :=
  ⟨old,fun f => commutes f⟩

def onLengths (S : Shape C) :
    Change (Bar.ident (cat (Vtx S.len))) (Bar.seq (includeBlocks S) (normalize S)) where
  val x := inside x
  natural f := funext fun i => Subtype.ext
    ((place_comp f i).symm.trans (congrArg (Arrow.comp (place _ i)) (outer_grow S f).symm))

theorem agrees (S : Shape C) (x : Vtx S.len → Nat) : old (entry S x) = grow S (inside x) := by
  apply ext
  exact (old_outer _).trans ((congrArg embedAt (outer_project S x)).trans
    ((diagonal_total x).trans (outer_grow S _).symm))

theorem cofinal (D : Diagram (CatAt S)) : HEquiv (D.restrict (includeBlocks S)) :=
  Bar.Diagram.deformation _ _ (onTerms S) (onLengths S) (agrees S) D

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
