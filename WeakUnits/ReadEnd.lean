module
public import WeakUnits.MappingEnd
public import WeakUnits.SliceStrings

@[expose] public section

/-! # Reading a map into a homotopy right extension as a family in the homotopy end -/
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

def read (p : Strand V m) (F : Index V W)
    (b : Bar.Cone (value F T (F.obj p.last)) (simplex k)) (v : Arrow k m) :
    (T.obj p.first).obj k :=
  (T.act (p.front v).val (p.front v).property).app
    (b.val ((principal p F).res v) (Arrow.ident _))

theorem read_res (p : Strand V m) (F : Index V W)
    (b : Bar.Cone (value F T (F.obj p.last)) (simplex k)) (v : Arrow k m) (w : Arrow l k) :
    read p F (b.pre (simplexMap w)) (w.comp v) = (T.obj p.first).act w (read p F b v) := by
  let q := (principal p F).res v
  have a := b.natural w q (Arrow.ident k)
  refine Eq.trans ?_ ((T.act (p.front v).val (p.front v).property).natural w _)
  refine Eq.trans ?_ (congrArg (T.act (p.front v).val (p.front v).property).app a.symm)
  refine Eq.trans ?_ (T.comp (p.front v).val ((p.res v).front w).val
    (p.front v).property ((p.res v).front w).property _).symm
  have e : (p.front (w.comp v)).val = D.mul (p.front v).val ((p.res v).front w).val :=
    congrArg Subtype.val (p.front_mul w v).symm
  have eq {a b} {f g : D.hom a b} (h : V.has f) (i : V.has g) (z : (T.obj b).obj l)
      (r : f = g) : (T.act f h).app z = (T.act g i).app z := by cases r; rfl
  exact eq _ _ _ e

variable (f : Mor (P.tensor (simplex n)) (extend F T))

def readMap (p : Strand V m) (u : Arrow m n) :
    Map (times (P.obj (F.obj p.last)) (simplex m)) (T.obj p.first) where
  app z := read p F ((f.val _).app (z.1,z.2.comp u)) z.2
  natural := by
    intro k l w z
    exact (congrArg (fun b => read p F b (w.comp z.2))
      ((f.val _).natural w (z.1,z.2.comp u))).trans (read_res p F _ z.2 w)

end Ran
end Positive
end WeakUnits.Theta
