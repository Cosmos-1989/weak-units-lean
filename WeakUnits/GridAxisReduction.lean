module
public import WeakUnits.DirectFold
public import WeakUnits.RecoverSegal
public import WeakUnits.RecursiveWalkingTest

@[expose] public section

/-! # The outer simplicial direction of a grid is injectively fibrant -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Site Strings
open Pasting (Arrow Map HEquiv WeakMap)
open Multi Prolong Prolong.Full Prolong.Full.InnerIndex
noncomputable section
variable {C : Cat} {Y : Pre (delta C)} {n : Nat}
def forgetInner (C : Cat) : Reduction (delta C) (delta base) where
  r := ⟨fun s => (s.1,()),fun f => (f.1,()),fun _ => rfl,fun _ _ => rfl⟩
  i := fixIndex C.pt
  toLower f := (f.1,())
  toHigher f := (f.1,C.last _)
  lower _ := rfl
  higher f := Prod.ext rfl (C.unique f.2).symm
  source _ _ := rfl
  target _ _ := rfl

theorem outer_regular (k : Regular Y) : Regular (atIndex Y C.pt) := by
  refine ⟨(forgetInner C).restrict_injective k.injective,?_,
    fun a _ => k.spines a C.pt⟩
  intro t
  change HEquiv (Y.act (x := (0,C.pt)) (y := (0,C.pt)) (Arrow.ident 0,C.unit C.pt))
  rw [C.unique (C.unit C.pt)]
  exact k.zero C.pt

theorem outer_recovered (k : Regular Y) :
    SegalFibrant (Support.thetaSystem 1) (recover (atIndex Y C.pt)) :=
  (outer_regular k).segal_fibrant
    (base_complete (row_injective (outer_regular k).fibrant 1))

end
end WeakUnits.Theta.Positive.Rect.Direct
