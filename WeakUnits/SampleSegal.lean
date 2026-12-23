module
public import WeakUnits.SamplePoints

@[expose] public section

/-! # Preservation of globularity and Segal maps under rectangular restriction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Pasting (StringDiagram)
open Boundary (closed good tests)
open Unital.Extension.Pin (unitStep)
variable {X : Pre (wreath C)} {S : Support C}
    (p : Transform (sample X) Y)

def stringMap (a : Nat) (t : C.Obj) :
    StringDiagram.Hom (Boundary.graph X (block a t)) (graph (rows Y) a t) where
  base := objectsAt p t
  arrow _ := p.val (1,t)
  left _ z := (objects_vertex p t (0 : Fin 2) z).symm
  right _ z := (objects_vertex p t (1 : Fin 2) z).symm

theorem sample_square (W : Wide C) (a : Nat) (t : C.Obj) :
    (((closed W.step X).spine (block a t)).map.thenMap
      ((closed W.step X).strings (block a t)).to).thenMap (stringMap p a t).map =
    (p.val (a,t)).thenMap (read (rows Y) a t) := by
  apply Map.ext
  intro m z
  apply StringDiagram.Entry.ext (fun i => objects_vertex p t i z)
  intro j
  change (p.val (1,t)).app ((X.act (column (block a t) j)).app z) = _
  rw [column_step]
  exact p.natural (x := (1,t)) (y := (a,t)) ((unitStep j).val,C.unit t) z

variable (w : ∀ x, HEquiv (p.val x))
include w

theorem point_equiv (t : C.Obj) : HEquiv (objectsAt p t) :=
  (HEquiv.of_iso (atZero X t)).comp (w _)

theorem sample_globular : Fixed.Globular (rows Y) := by
  intro t
  apply HEquiv.cancel_left (point_equiv p w C.pt)
  rw [objects_zero]
  exact point_equiv p w t

theorem regular (k : SegalFibrant S.wreathSystem X) (l : InjectiveFibrant Y) :
    Regular Y := by
  refine ⟨l,sample_globular p w,?_⟩
  have v : Fibrant (rows Y) := (forms C).restrict_fibrant l
  have g := good k (Wide.all C).step
  intro a t
  have j := (stringMap p a t).equiv (object_kan k.injective _) (Probes.object_kan v _)
    (fun _ => g.tests.source _) (fun _ => Fixed.vread_kan v t (0 : Fin 2))
    (point_equiv p w t) (fun _ => w _)
  have e := ((HEquiv.of_trivial (g.spinal (block a t))).comp
    (HEquiv.of_iso ((closed (Wide.all C).step X).strings (block a t)))).comp j
  rw [sample_square] at e
  exact HEquiv.cancel_left (w _) e


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
