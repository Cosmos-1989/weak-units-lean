module
public import WeakUnits.BandEquivalence
public import WeakUnits.IndexedCoproducts
public import WeakUnits.OccupiedSummands

@[expose] public section

/-! # Disjoint unions of rows indexed by ordered lists of objects -/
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

namespace Tables
open Pasting (discrete)
open Row (ord)
open Unital.Ordinal (Vtx atVertex)
open Unital.Extension.Pin (unitStep pair_cases)
variable {I : Type}

abbrev Names (I : Type) (a : Nat) := Fin (a+1) → I
abbrev Face (a b : Nat) := ord.Hom a b
def sub (z : Names I b) (u : Face a b) : Names I a := fun i => z (atVertex u.val i)

structure Table (I : Type) (C : Cat) where
  val : ∀ m, Names I m → Pre C
  pull : ∀ {a b} (u : Face a b) (z : Names I b), Transform (val b z) (val a (sub z u))
  ident : ∀ {a} (z : Names I a), pull (ord.one a) z = Transform.id (val a z)
  comp : ∀ {a b d} (u : Face a b) (v : Face b d) (z : Names I d),
    (pull v z).thenMap (pull u (sub z v)) = pull (ord.mul u v) z

namespace Table
variable (T : Table I C)
def total (a : Nat) := Assembly.fullSum (T.val a)

abbrev Piece (T : Table I C) (s : C.Obj) (z : Names I a) := (T.val a z).obj s

def actAt (u : Face a b) (f : C.hom s t) : Map ((T.total b).obj t) ((T.total a).obj s) where
  app z := ⟨sub z.1 u,((T.val _ _).act f).app (((T.pull u z.1).val t).app z.2)⟩
  natural g z := congrArg (Sigma.mk (sub z.1 u))
    ((((T.pull u z.1).val t).thenMap ((T.val _ _).act f)).natural g z.2)

theorem act_id (s : C.Obj) (x : ((T.total a).obj s).obj n) :
    (T.actAt (ord.one a) (C.unit s)).app x = x := by
  obtain ⟨z,w⟩ := x
  apply congrArg (Sigma.mk z)
  change ((T.val a z).act _).app (((T.pull (ord.one a) z).val s).app w) = w
  rw [T.ident]
  exact (T.val a z).ident w

theorem act_comp (u : Face a b) (v : Face b d) (f : C.hom r s) (g : C.hom s t)
    (x : ((T.total d).obj t).obj n) :
    (T.actAt u f).app ((T.actAt v g).app x) = (T.actAt (ord.mul u v) (C.mul f g)).app x := by
  obtain ⟨z,w⟩ := x
  apply congrArg (Sigma.mk (sub z (ord.mul u v)))
  refine (congrArg ((T.val _ _).act f).app ((T.pull u (sub z v)).natural g _)).trans ?_
  refine ((T.val _ _).comp f g _).trans ?_
  exact congrArg (fun p => ((T.val _ _).act (C.mul f g)).app ((Transform.val p t).app w))
    (T.comp u v z)

def rows : Space (lattice C) where
  obj x := (T.total x.1).obj x.2
  act f h := T.actAt ⟨f.1,h.1⟩ f.2
  ident t := T.act_id _ t
  comp _ _ _ _ t := T.act_comp _ _ _ _ t

theorem action (u : Face a b) (z : Names I b) (x : (T.Piece t z).obj n) :
    (act T.rows u.val u.property (C.unit t)).app ⟨z,x⟩ =
      ⟨sub z u,((T.pull u z).val t).app x⟩ :=
  congrArg (Sigma.mk (sub z u)) ((T.val _ _).ident _)

end Table

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
