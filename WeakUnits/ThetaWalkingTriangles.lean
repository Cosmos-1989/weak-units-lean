module
public import WeakUnits.ThetaLineSaturation
public import WeakUnits.CoherentInversion

@[expose] public section

/-! # The two alternating triangles exhibit the walking edge as an equivalence -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

open Theta.Positive (site)
open Theta.Positive.Boundary (closed)
open Theta.Positive.Outer (Tri cod legMap Inverse CompleteSegal)
open Theta.Strings (leg)
open Pasting.Arc (Rel)

abbrev ends (S : Pre (Theta.wreath (theta 0))) := closed (site 1) S

abbrev InverseEdge (S : Pre (Theta.wreath (theta 0))) :=
  Theta.Positive.Outer.Invertible (W := site 0) (X := S) (ends S)

namespace Walk
variable (g : Hom CSS.walking (read S))

def cell (m : Nat) (t : Fin (m+1) → Fin 2) : (S.obj (line m)).obj 0 :=
  g.app (p := (m,())) (k := 0) t

theorem along (a : (theta 1).hom (line m) (line n)) (t : Fin (n+1) → Fin 2) :
    (S.act a).app (cell g n t) = cell g m (fun i => t ((Coordinates.simplex a.outer).app i)) :=
  ((S.obj (line m)).ident _).symm.trans
    (g.nat (pair (Coordinates.simplex a.outer)) (Delta.ident 0) t).symm

def bits (x y i : Fin 2) : Fin 2 := if i = 0 then x else y

def cycle (x y : Fin 2) (i : Fin 3) : Fin 2 := if i = 1 then y else x

def arc (x y : Fin 2) : (arr S).obj 0 := cell g 1 (bits x y)

theorem src (x y : Fin 2) : (dom S).app (arc g x y) = cell g 0 (fun _ => x) :=
  along g (m := 0) (n := 1) (Theta.Strings.source (theta 0).pt) (bits x y)

theorem dst (x y : Fin 2) : (cod S).app (arc g x y) = cell g 0 (fun _ => y) :=
  along g (m := 0) (n := 1) (Theta.Strings.target (theta 0).pt) (bits x y)

theorem triangle (x y : Fin 2) :
    Tri S (arc g x y) (arc g y x) ((one S).app ((dom S).app (arc g x y))) := by
  have act (s : Theta.Strings.Side) := along g (m := 1) (n := 2) (leg (theta 0).pt s) (cycle x y)
  rw [src]
  refine ⟨cell g 2 (cycle x y),(act .fst).trans ?_,(act .snd).trans ?_,(act .out).trans ?_⟩
  · apply congrArg (cell g 1)
    funext i
    rcases MG.two i with rfl|rfl <;> rfl
  · apply congrArg (cell g 1)
    funext i
    rcases MG.two i with rfl|rfl <;> rfl
  refine Eq.trans ?_ (along g (m := 1) (n := 0) ((theta 1).last (line 1)) (fun _ => x)).symm
  apply congrArg (cell g 1)
  funext i
  rcases MG.two i with rfl|rfl <;> rfl

theorem inverse (x y : Fin 2) : InverseEdge S (arc g x y) :=
  ⟨arc g y x,(dst g x y).trans (src g y x).symm,(dst g y x).trans (src g x y).symm,
    ⟨_,triangle g x y,Rel.of_eq rfl⟩,⟨_,triangle g y x,Rel.of_eq rfl⟩⟩

theorem edge : InverseEdge S (cell g 1 id) := by
  have e : id = bits 0 1 := funext fun i => by rcases MG.two i with rfl|rfl <;> rfl
  rw [e]
  exact inverse g 0 1
end Walk

end Line

end
end WeakUnits.Rezk.Kan.Basis
