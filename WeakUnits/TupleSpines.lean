module
public import WeakUnits.FoldedTruncation
public import WeakUnits.ProductDiagrams

@[expose] public section

/-! # Projection from strings to the entire tuple of vertices -/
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

variable {z : Points Y a} {u : Points Z a}

open Prolong (graph read Segal v_e)
open Unital.Extension.Pin (unitStep)
open Pasting (PartialMap KanFibration val_eq)
open Assembly (fullProd gather project)

def adjacent (i : Fin a) (j : Fin 2) : Fin (a+1) :=
  Unital.Ordinal.atVertex (unitStep i).val j

abbrev edge (z : Points Y a) (i : Fin a) : Points Y 1 := z ∘ adjacent i

theorem two {P : Fin 2 → Prop} (h : P 0) (l : P 1) (i : Fin 2) : P i := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact h
  · exact l

abbrev strings (Y : Pre (delta C)) (a : Nat) (x : C.Obj) := (graph (rows Y) a x).strings

def projectNodes (Y : Pre (delta C)) (a : Nat) (x : C.Obj) :
    Map (strings Y a x) (pi (fun _ : Fin (a+1) => Y.obj (0,x))) :=
  ⟨fun t => t.vertex,fun _ _ => rfl⟩

theorem project_kan (h : InjectiveFibrant Y) (a : Nat) (x : C.Obj) :
    KanFibration (projectNodes Y a x) := by
  intro K U V i w p q e
  let g := graph (rows Y) a x
  let s (j : Fin a) : PartialMap V (pi (fun _ : Fin 2 => Y.obj (0,x))) :=
    ⟨fun t l r => q.val t l (adjacent j r),
      fun u t l => funext fun r => congrFun (q.natural u t l) _⟩
  have d (j : Fin a) : (p.post (g.column j)).post (coords Y 1 x) = (s j).restr i := by
    apply PartialMap.ext
    intro n t l
    funext r
    exact two (P := fun r => (coords Y 1 x).app ((p.val t l).column j) r =
        q.val t (i t l) (adjacent j r))
      (((p.val t l).left j).trans (congrFun (val_eq e t l) _))
      (((p.val t l).right j).trans (congrFun (val_eq e t l) _)) r
  have v (j : Fin a) := coordinates_kan h 1 x i w _ _ (d j)
  let f (j) := (v j).choose
  have b (j) := (v j).choose_spec
  exact ⟨⟨fun t l => ⟨q.val t l,fun j => (f j).val t l,
      fun j => congrFun (val_eq (b j).2 t l) 0,fun j => congrFun (val_eq (b j).2 t l) 1⟩,
    fun r t l => StringDiagram.Entry.ext (fun _ => congrFun (q.natural r t l) _)
      (fun j => (f j).natural r t l)⟩,
    PartialMap.ext fun t l => StringDiagram.Entry.ext (fun _ => congrFun (val_eq e t l).symm _)
      (fun j => val_eq (b j).1 t l),rfl⟩
end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
