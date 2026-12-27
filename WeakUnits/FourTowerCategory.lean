module
public import WeakUnits.FourTowerArrows
public import WeakUnits.RecursiveSection
public import WeakUnits.RelativeIsomorphism

@[expose] public section

/-! # The recursive relative category is isomorphic to the category of four-stage towers -/
namespace WeakUnits.Cells.Native.FourNerve
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf ClassOf atoms down Correct Related)
open Labels.Arrays (UnitMarking Admits point_marks)
open Disks (globes)
variable {U V W : Four.{0}}

open Rewriting.Construction.Tower.Replacement (withHoms recursive_source models realizationFunctor)
open Ordinary (RelFun)
open Native.Globular (Arrow)
variable {A B C : withHoms.Obj}

def object (A : withHoms.Obj) : Globular.Model 4 :=
  ⟨tower A.val.val,(recursive_source A).tower⟩

def morphism (p : withHoms.Hom A B) : Arrow (object A) (object B) :=
  Arrow.pack (u := strict p.val) ((marked_iff (recursive_source A) (recursive_source B)).mpr p.property)

theorem read_morphism (p : withHoms.Hom A B) : (morphism p).read = strict p.val :=
  Arrow.read_pack _

theorem detects_morphism (p : withHoms.Hom A B) :
    (Globular.source 4).weak (morphism p) ↔ withHoms.weak p := by
  change (morphism p).read.DK ↔ StrictMap.Weak p.val
  rw [read_morphism]
  exact dk_iff (recursive_source A) (recursive_source B)

def toTower : RelFun withHoms (Globular.source 4) where
  obj := object
  map := morphism
  one A := by
    exact Arrow.ext ((read_morphism (withHoms.one A)).trans
      (strict_id.trans (Arrow.read_id (object A)).symm))
  mul p q := by
    apply Arrow.ext
    refine (read_morphism _).trans ((strict_seq p.val q.val).trans ?_)
    refine Eq.trans ?_ (Arrow.read_seq (morphism p) (morphism q)).symm
    exact congr (congrArg Tower.Strict.seq (read_morphism p).symm) (read_morphism q).symm
  weak p := (detects_morphism p).mpr

theorem iso : Rezk.Kan.RelativeIso toTower where
  injective _ _ e := Subtype.ext (Subtype.ext (tower_injective
    (congrArg (fun u : Globular.Model 4 => u.val) e)))
  surjective := by
    intro X
    obtain ⟨U,h⟩ := tower_onto X.val
    have r : Recursive U := admissibility.mp (h.symm ▸ X.property)
    exact ⟨⟨⟨U,r.coherent⟩,r.comparisons⟩,Subtype.ext h⟩
  faithful := by
    intro X Y p q e
    exact Subtype.ext (strict_injective ((read_morphism p).symm.trans
      ((congrArg Arrow.read e).trans (read_morphism q))))
  full := by
    intro X Y p
    obtain ⟨q,h⟩ := strict_onto (U := X.val.val) (V := Y.val.val) p.read
    have s : (strict q).Marked := h.symm ▸ p.marked
    let u : withHoms.Hom X Y :=
      ⟨q,(marked_iff (recursive_source X) (recursive_source Y)).mp s⟩
    exact ⟨u,Arrow.ext ((read_morphism u).trans h)⟩
  reflects p := (detects_morphism p).mp

end
end WeakUnits.Cells.Native.FourNerve
