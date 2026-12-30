module
public import WeakUnits.PresentationConeIso
public import WeakUnits.ProperBarTheorem

@[expose] public section

/-! # The relative simplicial replacement is obtained by a trivial Segal cofibration -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n : Nat} {K L : Simp} {U : Sub K}
namespace Replacements
open Pasting (TrivialFibration)
open Positive.Entire.Segal (onFull on_part)
noncomputable section

def allFrames (D : Part P) : Transform (fullBar D) (boundaryBar (full P) D) :=
  ⟨fun _ => ⟨fun p => ⟨p,trivial⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def allMaps (D : Part P) (T : Pre C) :
    SimpIso ((fullBar D).maps T) ((boundaryBar (full P) D).maps T) where
  to := (includeBar _ _).into T
  inv := (allFrames D).into T
  left _ := rfl
  right _ := rfl

def components (B D : Part P) (T : Pre C) :
    Bar.Diagram.NatMap (coeff (full P) D T) (coeff B D T) where
  val p := (onFull (yo p.src) T).inv.thenMap ((cut B p.label).embed.const.into T)
  natural _ _ := rfl

theorem restrict_map (B D : Part P) (T : Pre C) :
    (includeBar B D).into T = (((allMaps D T).to.thenMap
      (comparison (full P) D T).to).thenMap (components B D T).onLimit).thenMap
        (comparison B D T).inv := by
  apply Map.ext
  intro n a
  exact (write_read B (((includeBar B D).into T).app a)).symm

variable {S : Stage B} {R : Support C} (h : S.Proper R) (k : SegalFibrant R T)
include h k

theorem on_piece (i : S.punctured.Obj) :
    TrivialFibration ((components B S.domain T).val i) := by
  refine TrivialFibration.seq (onFull (yo i.src) T).symm.trivial ?_
  apply (on_part (cut B i.label) T).mpr
  rw [h.overlap i]
  exact k.proper _ (h.nonglobe i)

theorem on_bar : TrivialFibration ((includeBar B S.domain).into T) := by
  rw [restrict_map]
  exact TrivialFibration.seq (TrivialFibration.seq
    (TrivialFibration.seq (allMaps _ _).trivial (comparison _ _ _).trivial)
      ((components _ _ _).trivial (on_piece h k))) (comparison _ _ _).symm.trivial

theorem on_relative : TrivialFibration ((previous B S.domain).into T) :=
  (pushout _ _).enriched (on_bar h k)

omit k in
theorem reflected :
    ∀ x, HEquiv ((Positive.Entire.Segal.map R (previous B S.domain)).val x) :=
  (Positive.Entire.Segal.detects _ _).mp fun _ v => HEquiv.of_trivial (on_relative h v)

end
end Replacements

end WeakUnits.Theta.Attachment
