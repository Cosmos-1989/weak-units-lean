module
public import WeakUnits.IndexedLabelsByHeight

@[expose] public section

/-! # Two diagrams compared to a common target and their strict spans -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels
variable {D D' D'' : J.Obj → Four.{0}} {R : Target J (siteCat 4)}

open View
structure Sides (R : Target J (siteCat 4)) where
  obj : Fin 2 → J.Obj → Four.{0}
  side : ∀ j, StrictAction (obj j)
  labelled : ∀ j, Labelled (side j) R

structure Span (B : Sides R) (M : StrictAction D) where
  leg : ∀ j, Projection M (B.side j)

namespace Span
variable {B : Sides R} {M : StrictAction D} (P : Span B M)

abbrev endAt (j) := (B.labelled j).pull (P.leg j)
abbrev ends₀ (j : Fin 2) : (maps (height₀.source M) R.at₀).obj 0 := (P.endAt j).stage₀
abbrev ends₁ (j : Fin 2) : (maps (height₁.source M) R.at₁).obj 0 := (P.endAt j).stage₁
abbrev ends₂ (j : Fin 2) : (maps (height₂.source M) R.at₂).obj 0 := (P.endAt j).stage₂
abbrev ends₃ (j : Fin 2) : (maps (height₃.source M) R.at₃).obj 0 := (P.endAt j).stage₃

end Span

/-- Preservation on the generating globe implies preservation everywhere
    on the subpresheaf consisting of generators and all lower sections. -/
theorem stable_letters {A B : System initial.{0} (site n)} {E F : Type}
    (L : Alphabet A E) (K : Alphabet B F)
    (p : NatMap (pureNerve A) (pureNerve B))
    (h : ∀ i, ∃ j, p.app (L.letter i) = K.letter j)
    {x} {t : (pureNerve A).obj x} (e : L.core.has t) :
    K.core.has (p.app t) := by
  refine ⟨e.1,fun v => ?_⟩
  obtain ⟨i,s⟩ := e.2 v
  obtain ⟨j,u⟩ := h i
  exact ⟨j,u.symm.trans ((congrArg p.app s).trans (p.natural (principal v) t))⟩

variable {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}

def Preserves₁ (M : StrictAction (J := J) (fun a => free₁ (E a))) : Prop :=
  ∀ {a b} (f : J.Hom a b) (i : Sigma (E b)), ∃ j,
    (on₁ (M.res f)).app ((letters₁ (E b)).letter i) = (letters₁ (E a)).letter j

def Preserves₁.action {M : StrictAction (J := J) (fun a => free₁ (E a))} (h : Preserves₁ M) :=
  height₁.act M (fun a => (letters₁ (E a)).core)
    (fun f => stable_letters _ _ _ (h f))

def Preserves₂ (M : StrictAction (J := J) (fun a => free₂ (G a))) : Prop :=
  ∀ {a b} (f : J.Hom a b) (i : Sigma (G b)), ∃ j,
    (on₂ (M.res f)).app ((letters₂ (G b)).letter i) = (letters₂ (G a)).letter j

def Preserves₂.action {M : StrictAction (J := J) (fun a => free₂ (G a))} (h : Preserves₂ M) :=
  height₂.act M (fun a => (letters₂ (G a)).core)
    (fun f => stable_letters _ _ _ (h f))

def Preserves₃ (M : StrictAction (J := J) (fun a => free₃ (K a))) : Prop :=
  ∀ {a b} (f : J.Hom a b) (i : Sigma (K b)), ∃ j,
    (on₃ (M.res f)).app ((letters₃ (K b)).letter i) = (letters₃ (K a)).letter j

def Preserves₃.action {M : StrictAction (J := J) (fun a => free₃ (K a))} (h : Preserves₃ M) :=
  height₃.act M (fun a => (letters₃ (K a)).core)
    (fun f => stable_letters _ _ _ (h f))

end
end WeakUnits.Theta.Indexed
