module
public import WeakUnits.IndexedProjections

@[expose] public section

/-! # Lemma 12.1 on the three successive free layers of a natural span -/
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
variable {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}

namespace Span
section Two
variable {M : StrictAction (J := J) (fun a => free₂ (G a))} (P : Span B M)

def across (f : J.Hom a b) (j : Fin 2) : StrictInput (G b) (R.obj a) :=
  input ((B.labelled j).mark a) ((M.res f).seq ((P.leg j).val a))

theorem across_value (f : J.Hom a b) (j : Fin 2) :
    (allLabels _ _).app ((cross (height₂.source M) R.at₂ f).app (P.ends₂ j)) =
      (P.across f j).scene := by
  apply Site.Label.ext
  intro x t _
  exact ((P.ends₂ j).natural f t).symm.trans
    (((B.labelled j).on₂_pull (P.leg j) ((on₂ (M.res f)).app t)).trans
      ((congrArg ((B.labelled j).stage₂.val a).app
        (Levels.seq₂ (M.res f) ((P.leg j).val a) t).symm).trans
        (Levels.value ((B.labelled j).mark a) _ t)))

theorem planes (H : Common R) (c : ∀ j, (B.labelled j).Covers)
    (h : Preserves₂ M) (g : (maps h.action.seeds R.at₂).obj 1)
    (e : ∀ j, (project h.action.embed R.at₂).app (P.ends₂ j) = atEnd g j) :
    h.action.Extends P.ends₂ g := by
  apply h.action.parts.extend_split P.ends₂ g H.split.lower.lower e
  intro a b f
  have v := StrictInput.on_all (H.presents a) (H.complete a) (H.top a) (P.across f)
    (fun j => c j a)
  rw [← funext (P.across_value f)] at v
  exact v

end Two

theorem paths {M : StrictAction (J := J) (fun a => free₁ (E a))} (P : Span B M)
    (H : Common R) (h : Preserves₁ M) (g : (maps h.action.seeds R.at₁).obj 1)
    (e : ∀ j, (project h.action.embed R.at₁).app (P.ends₁ j) = atEnd g j) :
    h.action.Extends P.ends₁ g :=
  H.paths E h.action P.ends₁ g e

theorem volumes {M : StrictAction (J := J) (fun a => free₃ (K a))} (P : Span B M)
    (H : Common R) (h : Preserves₃ M) (g : (maps h.action.seeds R.at₃).obj 1)
    (e : ∀ j, (project h.action.embed R.at₃).app (P.ends₃ j) = atEnd g j) :
    h.action.Extends P.ends₃ g :=
  H.volumes K h.action P.ends₃ g e

end Span

end
end WeakUnits.Theta.Indexed
