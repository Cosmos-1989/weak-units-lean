module
public import WeakUnits.StrictSumDescent

@[expose] public section

/-! # Small coproducts of marked strict globular models -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Recognition (LabelSquare Covers)
open Pasting (Partition)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open WeakUnits.Cells.Native.Globular (Model)
noncomputable section
variable {I : Type} {n : Nat}
variable (F : I → Model n)
open WeakUnits.Cells.Native.Globular (Arrow)
open Tower.Tensor (original)
variable {Y : Model n} (u : ∀ i, Arrow (F i) Y)

theorem factor (i : I) : (inc F i).seq (desc F u) = u i := by
  apply Arrow.ext
  rw [Arrow.read_seq, read_inc, desc_read]
  exact copair_at F u i

theorem ext (p q : Arrow (obj F) Y)
    (e : ∀ i, (inc F i).seq p = (inc F i).seq q) : p = q := by
  apply Arrow.ext
  refine Raw.ext (terms F) p.read q.read ?_
  intro i
  have t := congrArg Globular.Arrow.read (e i)
  rw [Arrow.read_seq,Arrow.read_seq,read_inc] at t
  exact t

theorem canonical (a : Arrow (obj F) Y) :
    (comparison F).thenMap a.send = collect F (fun i => (inc F i).seq a) := by
  apply Transform.ext
  rintro t m ⟨i,x⟩
  exact congrArg (fun z => (Transform.val z t).app (m := m) x)
    (Arrow.compose (inc F i) a).symm

variable {G : I → Model n}

def onArrows (v : ∀ i, Arrow (F i) (G i)) : Arrow (obj F) (obj G) :=
  desc F (fun i => (v i).seq (inc G i))

theorem natural (v : ∀ i, Arrow (F i) (G i)) :
    (comparison F).thenMap (onArrows F v).send =
      (Assembly.Sums.casesMap (Y := part F)
        (fun i => (v i).send.thenMap (Assembly.includeSum (part G) i))).thenMap
          (comparison G) := by
  rw [canonical]
  apply Transform.ext
  rintro t m ⟨i,x⟩
  have a : (inc F i).seq (onArrows F v) = (v i).seq (inc G i) :=
    factor F (fun j => (v j).seq (inc G j)) i
  exact congrArg (fun z => (Transform.val z t).app (m := m) x)
    ((congrArg Arrow.send a).trans (Arrow.compose (v i) (inc G i)))

end
end WeakUnits.Cells.Native.Union.Real
