module
public import WeakUnits.DiagramInverses
public import WeakUnits.LocalizationComparisons

@[expose] public section

/-! # From diagram zigzags to the universal mapping property of localization -/

namespace WeakUnits.Ordinary
variable {C D E : Relative.{1,0}} {I : Relative.{0,0}}
noncomputable section

open Rezk Rezk.Kan
variable {F : RelFun C D} {G : RelFun D C}

theorem Zigzag.homotopy {A : Relative.{0,0}} {u v : RelFun A C} (t : Zigzag u v)
    (c : WeakLaws C) : Homotopic (nerveMap u) (nerveMap v) := by
  induction t with
  | step e => exact Selected.homotopy c ⟨e.val,e.weak,e.natural⟩
  | refl => exact .refl _
  | rev _ a => exact .symm a
  | join _ _ a b => exact .trans a b

theorem Zigzag.global_chain {f g : RelFun C C} (t : Zigzag f g) : NaturalChain f g := by
  induction t with
  | step e => exact .step ⟨e.val,e.weak,fun i _ => e.natural i.arrow⟩
  | refl => exact .refl _
  | rev _ a => exact .rev a
  | join _ _ a b => exact .join a b

theorem DiagramInverses.nerve (d : DiagramInverses F G) (c : WeakLaws C) (e : WeakLaws D) :
    Resolved (nerveMap F) := by
  apply resolve (g := nerveMap G)
  · exact Selected.localize (F := F.follow G) (fun x => (d.1 _ (Selected.expand x)).homotopy c)
  exact (Selected.chain e d.2.global_chain).symm

theorem DiagramInverses.localization (d : DiagramInverses F G)
    (c : WeakLaws C) (e : WeakLaws D) (i : MG.Ids C) (j : MG.Ids D) :
    MG.Equivalence F :=
  (MG.standard _ i j).mp (CSS.of_resolved (d.nerve c e).joint)

end
end WeakUnits.Ordinary
