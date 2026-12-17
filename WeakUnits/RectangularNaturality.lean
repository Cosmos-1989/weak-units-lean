module
public import WeakUnits.CoherentNaturality

@[expose] public section

/-! # Naturality squares for the two marked mapping comparisons -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

end Positive
open Positive
namespace Disks
open Rect
variable {P Q : Space (site n)} {A : Marking (globes n) P} {D : Marking (globes n) Q}
variable {T X : Pre (theta n)}

theorem moves (h : Marking.Hom A D) (i : Fin n) (d : Directed (theta n))
    (e : d = (pair n i).dir) (v : (P.obj d.high).obj 0) (k : atDisk A i d v) :
    atDisk D i d ((h.map.val d.high).app v) := by
  subst d
  obtain ⟨z,g,r⟩ := k
  obtain rfl := eq_of_heq r
  exact ⟨_,h.keep i _ g,HEq.rfl⟩

noncomputable def moved (h : Marking.Hom A D) : Marking.Hom (rectMarks A) (rectMarks D) :=
  ⟨h.map.pull (rho n),fun i v k => moves h i _ (rectangular n i) v k⟩

theorem input (h : Marking.Hom A D) (T : Pre (theta n)) :
    (h.pre T).thenMap (comparison A T) =
      (comparison D T).thenMap ((moved h).before (T.pull (rho n).toFun)) := rfl

theorem target (A : Marking (globes n) P) (g : Transform T X) :
    (A.post g).thenMap (comparison A X) =
      (comparison A T).thenMap ((rectMarks A).after (g.pull (rho n).toFun)) :=
  Pasting.Map.ext fun r => Subtype.ext (congrArg (fun p => Pasting.Map.app p r.val)
    (Ran.coherent_target (rho n) P (arrow (site n) g)))

end Disks
end WeakUnits.Theta
