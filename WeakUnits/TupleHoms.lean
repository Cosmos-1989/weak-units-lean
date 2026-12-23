module
public import WeakUnits.TupleLabels

@[expose] public section

/-! # The hom of each chosen pair is computed by the theta hom family -/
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

variable (a b : (ob X).obj 0)
abbrev outerNodes (X : Pre (wreath C)) (x : C.Obj) :=
  Unital.Extension.Pin.nodes (restrict (Unital.outer C) X) (susp x)

abbrev names : Points T 1 := pair (designate F q a) (designate F q b)

def frame (t : D.Obj) : Map (pi (fun _ : Fin 2 => ob X)) (listAt T 1 t) :=
  Pasting.Families.map (fun _ => atObject F q t)

theorem frame_point (t : D.Obj) :
    (frame F q t).app (pair a b) = place T t (names F q a b) :=
  funext (pair_cases (atObject_last F q t a) (atObject_last F q t b))

theorem frame_square (t : D.Obj) (v : (X.obj (susp (F.obj t))).obj n) :
    (coords T 1 t).app ((q.val (1,t)).app v) =
      (frame F q t).app ((outerNodes X (F.obj t)).app v) :=
  funext fun j => (atObject_vertex F q t j v).symm

def compareHom : Transform ((hom X a b).pull F.toFun) (fibre T (names F q a b)) where
  val t := (homIso X a b (F.obj t)).to.thenMap
    (Pasting.Over.map (outerNodes X (F.obj t)) (coords T 1 t) (frame_square F q t)
      (frame_point F q a b t))
  natural := by
    intro t u n f v
    exact Subtype.ext (q.natural (x := (1,t)) (y := (1,u)) (Arrow.ident 1,f) v.val)

theorem compare_equiv (k : InjectiveFibrant X) (l : InjectiveFibrant T)
    (w : ∀ t, HEquiv (q.val t)) (t) :
    HEquiv ((compareHom F q a b).val t) :=
  (HEquiv.of_iso (homIso X a b (F.obj t))).comp
    (Pasting.Over.equiv _ _ (frame_square F q t) (frame_point F q a b t)
      (nodes_kan ((Unital.forms C).restrict_fibrant k) _)
      (coordinates_kan l _ _) (Pasting.Families.kan (fun _ => object_kan k (pt C)))
      (Pasting.Families.kan (fun _ => object_kan l (0,t)))
      (w (1,t)) (Pasting.Families.equiv (f := fun _ : Fin 2 => atObject F q t)
        (fun _ => object_equiv F q w t) (fun _ => object_kan k _) (fun _ => object_kan l _)))

theorem all_pairs (k : InjectiveFibrant X) (l : InjectiveFibrant T)
    (w : ∀ t, HEquiv (q.val t)) (z : Points T 1) :
    ∃ a b, ∃ f : Transform ((hom X a b).pull F.toFun) (fibre T z), ∀ t, HEquiv (f.val t) := by
  obtain ⟨a,s⟩ := (object_equiv F q w D.pt).onto (z 0)
  obtain ⟨b,t⟩ := (object_equiv F q w D.pt).onto (z 1)
  obtain ⟨g,u⟩ := shift l (s := names F q a b) (t := z) (pair_cases s t)
  exact ⟨a,b,(compareHom F q a b).thenMap g,fun v => (compare_equiv F q a b k l w v).comp (u v)⟩

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
