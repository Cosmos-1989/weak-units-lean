module
public import WeakUnits.MoveTuples
public import WeakUnits.TruncatedLayers

@[expose] public section

/-! # Vertices for the comparison between theta homs and rectangular fibres -/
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


open Prolong (lattice)
open Prolong.Full (rows)
open Prolong.Fixed (vertices_kan)
open Pasting.Families (pi)

open Outer (ob CompleteSegal)
open Outer.Action (hom)
open Prolong.Full (sample atZero)
open Prolong.Full.InnerIndex (descend)
open Unital.Extension.Pin (pair_cases nodes_kan atNodes)
variable (F : Index V W) {X : Pre (wreath C)} {T : Pre (delta D)}
variable (q : Transform (descend F (sample X)) T)

def atObject (t : D.Obj) : Map (ob X) (T.obj (0,t)) :=
  (atZero X (F.obj t)).to.thenMap (q.val (0,t))

abbrev designate (a : (ob X).obj 0) : (T.obj (0,D.pt)).obj 0 :=
  (atObject F q D.pt).app a

theorem atObject_last (t : D.Obj) (a : (ob X).obj 0) :
    (atObject F q t).app a = entry T t (designate F q a) := by
  have e := q.natural (x := (0,t)) (y := (0,D.pt)) (Arrow.ident 0,D.last t)
    ((atZero X (F.obj D.pt)).to.app a)
  refine Eq.trans (congrArg (q.val (0,t)).app ?_) e
  exact ((X.comp (uniform (Arrow.ident 0) (F.map (D.last t))) ((wreath C).last _) a).trans
    (congrArg (fun f => (X.act (x := block 0 (F.obj t)) (y := pt C) f).app a) ((wreath C).unique _))).symm

theorem atObject_vertex (t : D.Obj) (i : Fin (a+1))
    (z : (X.obj (block a (F.obj t))).obj n) :
    (atObject F q t).app ((X.act (Strings.vertex (block a (F.obj t)) i.val
        (Nat.le_of_lt_succ i.isLt))).app z) =
      ((atVertex T i).val t).app ((q.val (a,t)).app z) := by
  have e := q.natural (x := (0,t)) (y := (a,t)) (Arrow.pick i,D.unit t) z
  refine Eq.trans (congrArg (q.val (0,t)).app ?_) e
  exact (X.comp ((wreath C).last (block 0 (F.obj t))) (Strings.vertex
    (block a (F.obj t)) i.val (Nat.le_of_lt_succ i.isLt)) z).trans
      (congrArg (fun f => (X.act (x := block 0 (F.obj t))
        (y := block a (F.obj t)) f).app z) (Hom.ext rfl fun j => Fin.elim0 j))

def pair {I : Type} (a b : I) (i : Fin 2) : I := if i.val = 0 then a else b

def homIso (X : Pre (wreath C)) (a b : (ob X).obj 0) (x : C.Obj) :
    SimpIso ((hom X a b).obj x)
      (atNodes (restrict (Unital.outer C) X) (susp x) (pair a b)).toSimp where
  to := ⟨fun t => ⟨t.val,funext (pair_cases t.property.1 t.property.2)⟩,fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨t.val,congrFun t.property 0,congrFun t.property 1⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem object_equiv (w : ∀ t, HEquiv (q.val t)) (t : D.Obj) :
    HEquiv (atObject F q t) :=
  (HEquiv.of_iso (atZero X (F.obj t))).comp (w _)

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
