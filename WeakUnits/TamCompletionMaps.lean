module
public import WeakUnits.TamGlobularComparison

@[expose] public section

/-! # Preservation and reflection of equivalences on the two domains of comparison -/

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

structure Admissible (X : Space.{0} n) : Prop where
  fold : Fold n ((resolve n).obj X)
  top : TopHoms ((resolve n).obj X)
  unit : FibreDK ((resolve n).η X)

theorem of_globular (g : Globular X) (h : Diagram X) : Admissible X :=
  let a := comparison n g h
  ⟨a.1,a.2.1,a.2.2⟩

theorem of_discrete (h : Recursive.Essential.T X) : Admissible X :=
  of_globular (Recursive.Essential.globular h) (Recursive.Essential.diagram_j h)

def into (U : Pre (grid n)) : Transform U ((resolve n).obj (view U)) :=
  writeMap ((resolve n).η (view U))

theorem into_square (U : Pre (grid n)) :
    Square (standard U) (standard _) ((resolve n).η (view U)) (into U) :=
  fun x => congrArg (fun f => Hom.app f x) (read_write ((resolve n).η (view U))).symm

theorem into_equiv (h : Fold n U) (t) : HEquiv ((into U).val t) :=
  Square.pointwise (into_square U) (stable n (standard U) h) t

theorem into_natural (q : Transform U V) :
    q.thenMap (into V) = (into U).thenMap ((resolve n).map (readMap q)) := by
  apply read_injective
  change (readMap q).comp (readMap (writeMap _)) =
    (readMap (writeMap _)).comp (readMap _)
  rw [read_write,read_write]
  exact ((resolve n).natural _).symm

theorem of_complete (k : Fold n U) (t : TopHoms U) : Admissible (view U) :=
  let l : InjectiveFibrant ((resolve n).obj (view U)) := (resolve n).injective _
  ⟨push_fold k l _ (into_equiv k),(push_top k l _ (into_equiv k)).mp t,
    Square.dk (into_square U) k.injective l (into_equiv k)⟩

theorem of_middle (h : Diagram X) : Admissible (H X) :=
  of_globular (globular_H X) (Recursive.Essential.diagram_H h)

theorem Admissible.member (h : Admissible X) :
    (truncated n).member ((resolve n).obj X) := (truncated_iff _).mpr ⟨h.fold,h.top⟩

theorem preserves (a : Admissible X) (b : Admissible Y)
    (f : Hom X Y) (h : FibreDK f) (t) : HEquiv (((resolve n).map f).val t) := by
  have q : Square (standard _) (standard _)
      (readMap ((resolve n).map f)) ((resolve n).map f) := fun _ => rfl
  apply Square.named q a.fold b.fold a.top b.top a.unit _ t
  rw [(resolve n).natural]
  exact fibre_comp h b.unit

theorem reflects (a : Admissible X) (b : Admissible Y) (y : Input Y) (f : Hom X Y)
    (h : ∀ t, HEquiv (((resolve n).map f).val t)) : FibreDK f := by
  have w := fibre_comp a.unit (map_dk _ a.fold.injective b.fold.injective h)
  rw [(resolve n).natural] at w
  exact fibre_cancel_right y ((standard _).input b.fold) b.unit w

end Completion
end
end WeakUnits.Tamsamani.Coordinates
