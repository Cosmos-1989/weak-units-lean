module
public import WeakUnits.FoldedObjects

@[expose] public section

/-! # The Dwyer–Kan criterion in the injective n-fold model -/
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

open Tuple (Points fibre)

open Assembly (fullProd project gather)
open Pasting.Families (pi)
variable {I : Type} {E : I → Pre (product n)} {R : Pre (product (n+1))}

open Tuple (atObject designate names compareHom induced send compare_equiv)
open Outer.DK (onHom Essential FullyFaithful sends)
variable {R S : Pre (product (n+1))} (p : Transform R S)

abbrev labelled (R : Pre (product (n+1))) (x y : (ob (extension R)).obj 0) :=
  names (rho n) (X := extension R) (T := R) (evaluation R) x y

abbrev identification (R : Pre (product (n+1))) (x y : (ob (extension R)).obj 0) :=
  compareHom (rho n) (X := extension R) (T := R) (evaluation R) x y

theorem identification_equiv (k : Fold (n+1) R) (x y : (ob (extension R)).obj 0) (t) :
    HEquiv ((identification R x y).val t) :=
  compare_equiv (rho n) (X := extension R) (T := R) (evaluation R) x y
    k.extend.fibrant.injective k.injective k.counit t

theorem labels_sent (x y : (ob (extension R)).obj 0) :
    send p (labelled R x y) = labelled S (sends (fromAxis p) x) (sends (fromAxis p) y) :=
  funext (Tuple.two (P := fun i => send p (labelled R x y) i =
    labelled S (sends (fromAxis p) x) (sends (fromAxis p) y) i)
    (atObjects_square p x).symm (atObjects_square p y).symm)

theorem on_homs (k : Fold (n+1) R) (l : Fold (n+1) S) (h : OnHoms p) :
    Outer.DK.FullyFaithful (C := theta n) (fromAxis p) := by
  intro x y
  apply (detect (k.extend.hom x y).fibrant (l.extend.hom _ _).fibrant _).mp
  intro t
  apply HEquiv.cancel_right (identification_equiv l (sends (fromAxis p) x) (sends (fromAxis p) y) t)
  have aux (z : Tuple.Points S 1) (e : send p (labelled R x y) = z) :
      ∃ a : Map (((multi (hom (extension R) x y)).obj t)) ((fibre S z).obj t),
        HEquiv a ∧ ∀ j (b : ((multi (hom (extension R) x y)).obj t).obj j),
          (a.app b).val = (p.val (1,t)).app ((((identification R x y).val t).app b).val) := by
    subst z
    exact ⟨_,(identification_equiv k x y t).comp (h (labelled R x y) t),fun _ _ => rfl⟩
  obtain ⟨a,w,b⟩ := aux _ (labels_sent p x y)
  refine (congrArg HEquiv ?_).mp w
  apply Map.ext
  intro j z
  exact Subtype.ext ((b _ z).trans (eval_square p (1,t) z.val).symm)

theorem recognize (k : Fold (n+1) R) (l : Fold (n+1) S) (o : Onto p) (h : OnHoms p) :
    ∀ t, HEquiv (p.val t) :=
  (extension_iff k l p).mp ((Outer.DK.criterion _ k.extend l.extend).mpr
    ⟨essential p k l o,on_homs p k l h⟩)
end Multi
end
end Rect

end Positive
end WeakUnits.Theta
