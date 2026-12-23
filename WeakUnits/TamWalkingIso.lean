module
public import WeakUnits.TamFibreChart
public import WeakUnits.TupleGroupoid
public import WeakUnits.TupleCompleteness

@[expose] public section

/-! # Strict inverse triangles for a walking isomorphism in every rectangular dimension -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

def interval (n : Nat) := view (n := n+1) (walk (grid n))

def tip (n : Nat) (i : Fin 2) : Obj (interval n) := fun _ => i

theorem interval_globular (n : Nat) : Globular (interval n) := by
  intro p k x q l a b e s t
  exact congrArg (fun d : Delta q.1 p.1 => x ∘ d.app) e.1

theorem tips_related (t : Cell (interval n) 1) :
    Related Eqv (tip n (t 0)) (tip n (t 1)) t t := by
  have h : Over (interval n) (pair (interval n) (tip n (t 0)) (tip n (t 1))) t := by
    intro i
    apply Theta.Positive.Rect.Tuple.two _ _ i
    · rfl
    · rfl
  exact ⟨⟨t,h⟩,⟨t,h⟩,rfl,rfl,Recursive.Essential.refl _⟩

def inverseTriangle (n : Nat) (x y : Fin 2) : Cell (interval n) 2 :=
  fun i => if i.val = 1 then y else x

theorem joined (n : Nat) (x y : Fin 2) : Eqv (interval n) (tip n x) (tip n y) := by
  let t := inverseTriangle n x y
  let s := inverseTriangle n y x
  have aux (a b : Cell (interval n) 1) (h : a 0 = b 0) (l : a 1 = b 1) : a = b :=
    funext (Theta.Positive.Rect.Tuple.two (P := fun i => a i = b i) h l)
  have e (a b : Cell (interval n) 1) (h : a 0 = b 0) (l : a 1 = b 1) :
      Related Eqv (tip n (a 0)) (tip n (a 1)) a b :=
    aux a b h l ▸ tips_related a
  exact Recursive.Essential.Closure.step ⟨t,s,
    e (face (spineEdge 0) t) (face (spineEdge 1) s) rfl rfl,
    e (face (spineEdge 1) t) (face (spineEdge 0) s) rfl rfl,
    e (face (Delta.edge 0 2 (by decide)) t) (face (Delta.drop 1) (tip n x)) rfl rfl,
    e (face (Delta.edge 0 2 (by decide)) s) (face (Delta.drop 1) (tip n y)) rfl rfl⟩

end
end WeakUnits.Tamsamani.Coordinates
