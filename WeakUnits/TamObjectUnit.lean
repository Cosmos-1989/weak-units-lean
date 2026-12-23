module
public import WeakUnits.TamLayerInheritance
public import WeakUnits.OccupiedSummands

@[expose] public section

/-! # The object names cover the whole zero row up to equivalence -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

namespace Completion

open Theta.Positive.Assembly.Sums (disc discrete_complete)
open Theta.Positive.Rect.Tuple (entry entry_natural)

theorem disc_fold (n) (I : Type) : Fold n (disc (grid n) I) :=
  Theta.Positive.Rect.Multi.forward (discrete_complete n I)
    (Theta.DiscreteTarget.fibrant _) (Transform.id _)
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)

def objectConstants (A : Space.{0} (n+1)) :
    Hom (view (disc (grid n) (Obj A))) (layer A 0) where
  app := fun {p k} x => constantAt A p k x
  nat := by
    intro p q k l b t x
    change constantAt A p k x = A.res _ _ (constantAt A q l x)
    unfold constantAt
    erw [A.comp,Op.comp_drop,Delta.comp_drop]

def zeroChart (g : Globular A) : Chart (layer A 0) (disc (grid n) (Obj A)) :=
  let h : Iso (objectConstants A) := fun p k => outer_discrete g p k
  ⟨Recursive.inverse h,Recursive.iso_inverse h⟩

def label (f : Hom A (view S)) : Transform (disc (grid n) (Obj A)) (lane S 0) where
  val t :=
    { app := fun {k} x => (S.obj (0,t)).constant (entry S t (object S (f.app x))) k
      natural := fun u _ => ((S.obj (0,t)).constant_natural _ u).symm }
  natural := by
    intro s t k b x
    exact (congrArg (fun w => (S.obj (0,s)).constant w k)
      (entry_natural (Y := S) b (object S (f.app x)))).symm.trans
        (((lane S 0).act b).natural (Arrow.drop k) _).symm

theorem label_square (f : Hom A (view S)) (g : Globular A) :
    Square (zeroChart g) ((standard S).height 0) (layerMap f 0) (label f) := by
  intro p k x
  let y := (zeroChart g).map.app x
  have e : constantAt A p k y = x :=
    Recursive.back (f := objectConstants A) (fun p k => outer_discrete g p k) x
  have d : Op.drop (cons 0 p) = join (Delta.ident 0) (Op.drop p) :=
    Prod.ext (Delta.to_zero (Delta.ident 0)).symm rfl
  refine (congrArg f.app e.symm).trans ((f.nat (Op.drop (cons 0 p)) (Delta.drop k) y).trans ?_)
  erw [d]
  exact constant_node (S := S) (f.app y) p k

theorem label_equiv {R : Completion n} (h : Stable R) (g : Globular A) (t) :
    HEquiv ((label (R.toRows A)).val t) := by
  apply Square.pointwise (label_square _ g)
  intro p
  have w := h (zeroChart g) (disc_fold _ _) p
  have a : HEquiv (onAxis (R.levelUnit A) (cons 0 p)) :=
    HEquiv.cancel_right (HEquiv.of_iso (verticalIso (R.levels A) (cons 0 p)))
      (w.comp (HEquiv.of_iso (verticalIso _ p)))
  exact a.comp (read_axis (replace _) (replace_equiv _) (cons 0 p))

theorem rows_zero {R : Completion n} (h : Stable R) (g : Globular A) :
    Theta.Positive.Rect.Prolong.Fixed.Globular (Theta.Positive.Rect.Prolong.Full.rows (R.rows A)) :=
  fun t => (Theta.Positive.Rect.Prolong.Full.InnerIndex.action_iff
    (label (R.toRows A)) (label_equiv h g) ((grid n).last t)).mp
      ⟨Pasting.identity _,.refl _,.refl _⟩

end Completion
end
end WeakUnits.Tamsamani.Coordinates
