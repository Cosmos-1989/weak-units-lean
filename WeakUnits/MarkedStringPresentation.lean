module
public import WeakUnits.ChosenMappingTest

@[expose] public section

/-! # Mapping-space presentations with an arbitrary simplicial space of marked strings -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable {X Y Z U : Tamsamani.Space.{1} 1} {M : X.pt MG.edge 0 → Prop}

structure Presents (M : X.pt MG.edge 0 → Prop) (i : Tamsamani.Hom X Y) : Prop where
  complete : CSS.Complete Y
  lands : ∀ (Z : Tamsamani.Space.{1} 1), Lands (MG.selected M Z) (Rezk.Kan.restrict i Z)
  test : ∀ {Z : Tamsamani.Space.{1} 1}, CSS.Complete Z → Invertible (MG.markedPre (lands Z))

namespace Presents

variable {i : Tamsamani.Hom X Y} {j : Tamsamani.Hom X U}
    (a : Presents M i) (b : Presents M j)
include a

theorem reflect (h : CSS.Complete Z) {f g : Tamsamani.Hom Y Z}
    (p : Homotopic (i.comp f) (i.comp g)) : Homotopic f g := by
  have l : Homotopic ((name f).comp (MG.markedPre (a.lands Z)))
      ((name g).comp (MG.markedPre (a.lands Z))) :=
    Closed.reflect (MG.selected_closed M Z) p.names
  exact ((a.test h).reflect l).values

theorem factors (h : CSS.Complete Z) (f : Tamsamani.Hom X Z)
    (hf : Lands (MG.selected M Z) (name f)) :
    ∃ g : Tamsamani.Hom Y Z, Homotopic (i.comp g) f ∧
      ∀ g' : Tamsamani.Hom Y Z, Homotopic (i.comp g') f → Homotopic g' g := by
  let x := land (name f) hf
  obtain ⟨s,_,r⟩ := a.test h
  have p : Homotopic (i.comp (Rezk.Kan.value (x.comp s))) f :=
    ((r.pre x).symm.post (incl _)).values
  exact ⟨_,p,fun g' q => a.reflect h (q.trans p.symm)⟩

include b

theorem criterion {f : Tamsamani.Hom Y U} (p : Homotopic (i.comp f) j) :
    Invertible f := by
  refine Localization.Equivalence.invertible (G := CSS.Tests) ?_ a.complete b.complete
  intro Z d
  apply (a.test d).cancel_right
  exact (b.test d).replace (Closed.reflect (MG.selected_closed M Z) (p.symm.before Z).zero)

theorem compare :
    ∃ f : Tamsamani.Hom Y U, Homotopic (i.comp f) j ∧ Invertible f ∧
      ∀ f' : Tamsamani.Hom Y U, Homotopic (i.comp f') j → Homotopic f' f := by
  obtain ⟨f,h,k⟩ := a.factors b.complete j
    (fun x => b.lands _ ((name (Tamsamani.Hom.id U)).app x))
  exact ⟨f,h,a.criterion b h,k⟩
end Presents

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
