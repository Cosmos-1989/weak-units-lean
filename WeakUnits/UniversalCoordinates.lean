module
public import WeakUnits.FoldedExtensions

@[expose] public section

/-! # Compatibility of the recursive unit with arbitrary choices of tuple coordinates -/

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
open Theta.SmallObject (Mono)

theorem unique {c : Chart X U} {f : Hom X (view V)} {a : Transform U V}
    (h : Square c (standard V) f a) : c.realize f = a := by
  apply Transform.ext
  intro t k y
  obtain ⟨p,rfl⟩ := idx_surj t
  obtain ⟨s,rfl⟩ := (c.iso p k).2 y
  exact (c.square f s).symm.trans (h s)

theorem post (c : Chart X U) (f : Hom X (view V)) (a : Transform V W) :
    c.realize (f.comp (readMap a)) = (c.realize f).thenMap a :=
  unique fun {p _} s => congrArg (a.val (idx p)).app (c.square f s)

theorem lane_unit (c : Chart A S) (R : Completion n) (m : Nat) :
    laneMap (c.realize (R.levelUnit A)) m =
      ((c.height m).realize (R.η (layer A m))).thenMap (R.insert A m) := by
  apply Transform.ext
  intro t k y
  obtain ⟨p,rfl⟩ := idx_surj t
  obtain ⟨s,rfl⟩ := ((c.height m).iso p k).2 y
  have a := c.square (R.levelUnit A) (p := cons m p) (k := k) s
  have b := (c.height m).square (R.η (layer A m)) (p := p) (k := k) s
  exact a.symm.trans b

def UniversalUnit (R : Completion n) : Prop := ∀ {X : Space.{0} n} {U : Pre (grid n)}
  (c : Chart X U), Universal (c.realize (R.η X))

theorem initial {L : Space.{0} 0} {P : Pre (grid 0)} (c : Chart L P) :
    Universal (c.realize (start L)) := by
  apply of_equivalence
  · intro t k y z h
    obtain ⟨p,rfl⟩ := idx_surj t
    obtain ⟨s,rfl⟩ := (c.iso p k).2 y
    obtain ⟨u,rfl⟩ := (c.iso p k).2 z
    exact congrArg c.map.app ((c.square (start L) s).trans
      (h.trans (c.square (start L) u).symm))
  exact Square.pointwise (c.square (start L))
    (fun p => HEquiv.of_iso (verticalIso (point L) p).symm)

theorem universal_base : UniversalUnit base := by
  intro L P c
  change Universal (c.realize ((start L).comp (readMap (Theta.SmallObject.Replacement.unit _))))
  rw [post]
  exact (initial c).comp
    ⟨Theta.Positive.Entire.Fill.mono _ _,fun {_} k => replacement_universal _ k.injective⟩

end Completion
end
end WeakUnits.Tamsamani.Coordinates
