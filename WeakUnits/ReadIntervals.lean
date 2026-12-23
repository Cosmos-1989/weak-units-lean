module
public import WeakUnits.ConsecutiveReading
public import WeakUnits.DensityStep
public import WeakUnits.InvariantEnd

@[expose] public section

/-! # Read the Segal data of a rectangular diagram along every interval -/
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

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Pasting.Over.Fields (Record)
open Boundary

variable (S : Shape C)

abbrev idC (C : Cat) := identical (Wide.all C)
abbrev intervalR (R : Space (lattice C)) (S : Shape C) :=
  (Ran.value (index C) R S).reindex (includeIntervals (idC C) S)

def readRows : Bar.Diagram.NatMap (intervalR R S) (barDiagram (boundary R) (idC C) S) where
  val a := ((read R a.val.src.1 a.val.src.2).thenMap (frame O _ _).inv).thenMap
    (coordinates (boundary R) a).to
  natural := by
    intro a b n g z
    refine Record.ext (Record.ext rfl (fun i => ?_)) (fun j => ?_)
    · exact read_pt O g.mem.1 (parameter g) _ _ (next_loc g i.property) z
    exact read_edge O g.mem.1 (parameter g) (consecutive_leg g) (next_col g j.property) z

open Unital.Extension.Pin (nodes nodes_kan pair_cases)

def endpointIso (P : Space (Unital.outer C)) :
    SimpIso (Pasting.Families.pi fun _ : Fin 2 => P.obj (pt C)) (Ran.ground P).ends where
  to := ⟨fun x => ⟨(),x 0,x 1,rfl,rfl⟩,fun _ _ => rfl⟩
  inv :=
    { app := fun z i => if i.val = 0 then z.left else z.right
      natural := fun _ _ => funext (pair_cases rfl rfl) }
  left _ := funext (pair_cases rfl rfl)
  right t := by apply Boundary.Pair.ext <;> rfl

theorem endpoint_fibration {P : Space (Unital.outer C)} (k : Fibrant P) (t : C.Obj) :
    KanFibration ((Ran.ground P).endpoint t) :=
  Bar.Diagram.NatMap.kan_seq (nodes_kan k (susp t)) (TrivialFibration.kan (endpointIso P).trivial)


def verticesIso (P : Space (Unital.outer C)) (I : Type) :
    SimpIso ((Ran.ground P).vertices I).space (Pasting.Families.pi fun _ : I => P.obj (pt C)) where
  to := ⟨fun x i => x.item i,fun _ _ => rfl⟩
  inv := ⟨fun x => ⟨(),x,fun _ => rfl⟩,fun _ _ => rfl⟩
  left _ := Record.ext rfl (fun _ => rfl)
  right _ := rfl

theorem intervals_equiv_of (k : ∀ x, KanObject (R.obj x))
    (l : Fibrant (extended R)) (h : Segal R) : HEquiv (readRows O S).onLimit := by
  refine (readRows O S).equiv (fun a => k a.val.src) (fun a => ?_)
    (fun a => ((h _ _).comp (.of_iso (frame O _ _).symm)).comp
      (.of_iso (coordinates (boundary R) a)))
  let p := extended R
  intro X U V i h
  exact KanFibration.domain (p := (bars (boundary R) a).proj)
    (bars_kan _ (endpoint_fibration l _))
    (KanFibration.domain (TrivialFibration.kan (verticesIso p _).trivial)
      (Pasting.Families.kan (fun _ => Probes.object_kan l (pt C)))) i h

theorem intervals_equiv (k : Fibrant R) (h : Segal R) : HEquiv (readRows O S).onLimit :=
  intervals_equiv_of O S (Probes.object_kan k) (fibrant R k) h

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
