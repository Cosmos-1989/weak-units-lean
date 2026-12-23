module
public import WeakUnits.TupleFibre

@[expose] public section

/-! # Injective fibrancy and universal property of fixed-tuple fibres -/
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

def point (B : Pre C) (Y : Pre (delta C)) (x : (Y.obj (0,C.pt)).obj 0) :
    Transform B (lane Y 0) where
  val t := ⟨fun _ => (Y.obj (0,t)).constant (entry Y t x) _,
    fun v _ => ((Y.obj (0,t)).constant_natural _ v).symm⟩
  natural := by
    intro s t n f v
    exact ((congrArg (fun w => (Y.obj (0,s)).constant w n) (entry_natural (Y := Y) f x)).symm.trans
      (((lane Y 0).act f).natural (Arrow.drop n) _).symm)

def factor (p : Transform B (lane Y a)) (z : Points Y a)
    (e : ∀ j, p.thenMap (atVertex Y j) = point B Y (z j)) :
    Transform B (fibre Y z) where
  val x :=
    { app := fun t => ⟨(p.val x).app t,fixed_iff.mpr fun j =>
        congrArg (fun r => (Transform.val r x).app t) (e j)⟩
      natural := fun u t => Subtype.ext ((p.val x).natural u t) }
  natural f t := Subtype.ext (p.natural f t)

theorem forget_point (p : Transform A (fibre Y z)) (j : Fin (a+1)) :
    (p.thenMap (forget Y z)).thenMap (atVertex Y j) = point A Y (z j) :=
  Transform.ext fun t _ v => fixed_iff.mp ((p.val t).app v).property j

theorem injective (k : InjectiveFibrant Y) (z : Points Y a) :
    InjectiveFibrant (fibre Y z) := by
  intro A B f h v p
  obtain ⟨g,e,r⟩ := lift_nodes k f h v (p.thenMap (forget Y z))
    (fun j => point B Y (z j)) (fun j => (forget_point p j).symm)
  exact ⟨factor g z r,Transform.ext fun t _ q =>
    Subtype.ext (congrArg (fun s => (Transform.val s t).app q) e)⟩

theorem coordinates_kan (k : InjectiveFibrant Y) (a) (x) :
    Pasting.KanFibration (coords Y a x) :=
  vertices_kan ((Prolong.Full.forms C).restrict_fibrant k) a x

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
