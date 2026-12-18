module
public import WeakUnits.UnderCover
public import WeakUnits.FixedSpines

@[expose] public section

/-! # Lower completeness descends along essentially surjective fixed-vertex equivalences -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

open Pasting.MappingPath (last fibration)
open Boundary (under suspended)
open Outer (Total)
variable {X Y : Pre (theta (n+1))} {f : Transform X Y}

def InnerComplete (X : Pre (theta (n+1))) :=
  Total n (under (C := theta n) X)
    (suspended (W := site n) (Boundary.closed (site (n+1)) X))

theorem inner_complete (k : SegalFibrant (Support.thetaSystem (n+1)) X) (l : InjectiveFibrant Y)
    (h : FixedEquiv (C := theta n) f) (e : Outer.DK.Essential (C := theta n) f)
    (c : InnerComplete X) : InnerComplete Y := by
  let q := Outer.DK.points f
  let S := Support.thetaSystem n
  have a : KanObject (ob X) := object_kan k.injective _
  have b : KanObject (ob Y) := object_kan l _
  have d : KanFibration (last q) := fibration _ a b
  have t := covers q a b (fun x => Pasting.ComponentsOf.image_zero.mpr (e x))
  let g := (induced f).thenMap (insert q)
  have w (i) : HEquiv (g.val i) := through_paths h a (tips_kan k.injective S i) l S
  have r := Boundary.Core.segal (n := n+1) (Boundary.good k _) (Pasting.discrete_kan _)
    (injective (last q) l d) g w
  have u := (Boundary.good k (site (n+1))).next
  have v := (Boundary.good r (site (n+1))).next
  have z := Boundary.good (fixed_spines k l h e) (site (n+1))
  have m : InnerComplete (obj (last q)) :=
    Total.transfer c u v (Outer.Transport.underMap g) (fun x => w (susp x))
  exact (cover (last q) ⟨d,t⟩).total v m z.next
    (z.tests.ends_kan (Pasting.discrete_kan _))

end Change

end
end Unital

end Positive
end WeakUnits.Theta
