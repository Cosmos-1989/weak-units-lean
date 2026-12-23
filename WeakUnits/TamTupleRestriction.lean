module
public import WeakUnits.TamTuplePullback

@[expose] public section

/-! # Equivalences on the individual tuple fibres of a rowwise comparison -/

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

open Theta.Positive.Assembly (fullSum)
open Theta.Positive.Assembly.Sums (casesMap)
open Theta.Positive.Rect.Tuple (coords coordinates_kan forget)
variable (f : Hom A (view S))

open Recursive (sumSplit splitLayer)
open Recursive.Essential (fibre_sum_iff fibre_cancel_right fibre_iso)

structure RowTests (f : Hom A (view S)) : Prop where
  injective : InjectiveFibrant S
  names : ∀ t, HEquiv ((label f).val t)
  layers : ∀ m, Fold n (lane S m) ∧ TopHoms (lane S m) ∧ FibreDK (layerMap f m)

theorem rowTests {R : Completion n} (s : Stable R) (c : Comparison R)
    (g : Globular A) (h : Diagram A) : RowTests (R.toRows A) :=
  ⟨R.rows_injective A,label_equiv s g,level_comparison c g h⟩

theorem pieces_good (r : RowTests f) (m) :
    Fold n (pieces f m) ∧ TopHoms (pieces f m) := by
  have w := project_equiv f r.injective r.names m
  exact ⟨(r.layers m).1.pull (pieces_injective f r.injective m) (project f m) w,
    TopHoms.pull (pieces_injective f r.injective m) (r.layers m).1.injective
      (project f m) w (r.layers m).2.1⟩

theorem piece_good (r : RowTests f) (a : Tuple A m) :
    Fold n (piece f a) ∧ TopHoms (piece f a) :=
  summand (piece_injective f r.injective) (pieces_good f r m).1 (pieces_good f r m).2 a

def part (a : Tuple A m) : Hom (fibre A a) (view (piece f a)) :=
  (fibreNat f a).comp (identify _)

def arrange (g : Globular A) (m) : Hom (layer A m) (view (pieces f m)) where
  app x := ⟨tuple A x,(part f (tuple A x)).app ⟨x,over_of_good (g x)⟩⟩
  nat := by
    intro p q k l b s x
    have e : Over A (tuple A x) ((layer A m).res b s x) := (over_of_good (g x)).res b s
    have aux (a : Tuple A m) (h : Over A a ((layer A m).res b s x)) :
        (⟨a,(part f a).app ⟨_,h⟩⟩ : (view (pieces f m)).pt p k) =
        ⟨tuple A ((layer A m).res b s x),(part f _).app ⟨_,over_of_good (g _)⟩⟩ := by
      cases Over.unique h
      rfl
    exact (aux _ e).symm.trans
      (congrArg (Sigma.mk (tuple A x)) ((part f _).nat b s ⟨x,over_of_good (g x)⟩))

theorem arranged (r : RowTests f) (g : Globular A) (m) : FibreDK (arrange f g m) :=
  fibre_cancel_right (g := readMap (project f m))
    ((standard _).input (pieces_good f r m).1) ((standard _).input (r.layers m).1)
    (map_dk _ (pieces_injective f r.injective m) (r.layers m).1.injective
      (project_equiv f r.injective r.names m)) (r.layers m).2.2

theorem part_dk (r : RowTests f) (g : Globular A) (m) : ∀ a : Tuple A m, FibreDK (part f a) := by
  refine (fibre_sum_iff (splitLayer g m) (sumSplit (fun a => view (piece f a)))
    (part f) (arrange f g m) ?_).mpr (arranged f r g m)
  intro a p k y
  obtain ⟨x,hx⟩ := y
  cases Over.unique hx
  rfl

theorem restricted (r : RowTests f) (g : Globular A) (a : Tuple A m) :
    FibreDK (fibreNat f a) :=
  fibre_cancel_right (g := identify _) (((standard S).cut _).input (piece_good f r a).1)
    ((standard _).input (piece_good f r a).1) (fibre_iso (identify_iso _)) (part_dk f r g m a)

end Completion
end
end WeakUnits.Tamsamani.Coordinates
