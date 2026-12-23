module
public import WeakUnits.FoldedLocalization
public import WeakUnits.DenseRim
public import WeakUnits.RimEquivalence

@[expose] public section

/-! # Top hom truncation and its recursive hom criterion on theta spaces -/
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
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Ordinary (RelFun Relative)
open Ordinary Rezk
open Tamsamani.Recursive (Closed homotopyLeg)

open Pasting (Truncated)
open Outer (ob)
open Outer.Action (hom)

def Top : ∀ {n}, Pre (theta n) → Prop
  | 0, X => Truncated (X.obj ())
  | n+1, X => (topRim n).ZeroFibres X

theorem Top.reflect (k : CompleteSegal X) (l : CompleteSegal Y)
    (p : Transform X Y) (w : ∀ t, HEquiv (p.val t)) (g : Top Y) : Top X := by
  cases n with
  | zero => exact Truncated.pull (object_kan k.fibrant.injective ()) (w ()) g
  | succ n => exact (topRim n).reflect k.fibrant.injective l.fibrant.injective w g

def truncated (n : Nat) : Class n where
  contains X := CompleteSegal X ∧ Top X
  complete k := k.1
  stable := by
    intro X Y a b f h
    obtain ⟨u,w⟩ := Row.reverse a.1.fibrant.injective f h
    exact ⟨b,a.2.reflect b a.1 u w⟩

open Outer.Disk (lowest higher lower bottom)
variable {X : Pre (theta (n+1))}

theorem Top.homs (k : CompleteSegal X) (h : Top X)
    (a b : (ob (C := theta n) X).obj 0) : Top (n := n) (hom X a b) := by
  cases n with
  | zero =>
    apply truncated_if_inhabited
    intro u
    exact (bottom u).symm.truncated (h _)
  | succ n =>
    apply (topRim n).check_components (k.hom a b).fibrant.injective
    intro t
    exact ⟨t,rfl,(lower (topRim n) (topRim (n+1)) (fun _ => rfl) t).symm.truncated (h _)⟩

theorem Top.of_dense (k : CompleteSegal X) {I : Type} (p : I → (ob (C := theta n) X).obj 0)
    (v : Outer.DK.Dense (X := X) p)
    (g : ∀ i j, Top (n := n) (hom X (p i) (p j))) : Top X := by
  cases n with
  | zero => exact lowest k.fibrant v g
  | succ n => exact Outer.Disk.higher k.fibrant v g

theorem top_iff (k : CompleteSegal X) :
    Top X ↔ ∀ a b : (ob (C := theta n) X).obj 0, Top (n := n) (hom X a b) :=
  ⟨Top.homs k,Top.of_dense k id (fun x => ⟨x,rfl⟩)⟩

end Multi
end
end Rect

end Positive
end WeakUnits.Theta
