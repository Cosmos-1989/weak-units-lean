module
public import Geometry.CylinderComparisons
public import Geometry.StrictCylinderFunctor
public import WeakUnits.BivariantRestrictions

@[expose] public section

/-! # Mapping spaces and strict marked labellings as bifunctors on genuine categories -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

set_option maxHeartbeats 60000

def tests (n : ℕ) : ObjectProperty (Full (theta n)) := Complete

abbrev Targets (n : ℕ) := (tests n).FullSubcategory
abbrev Pairs (n : ℕ) := (PositiveDiagram n)ᵒᵖ × Targets n

abbrev marks (a : Pairs n) := a.1.unop.marking
abbrev value (a : Pairs n) := a.2.obj

variable {a b c : Pairs n}

abbrev input (f : a ⟶ b) : Marking.Hom (marks b) (marks a) := f.1.unop
abbrev output (f : a ⟶ b) := readMap f.2.hom

section
variable {C : Theta.Cat} {X Y Z T U V : Full C}

def onMaps (p : Y ⟶ X) (q : T ⟶ U) : Mapping X T ⟶ Mapping Y U :=
  pre p T ≫ post Y q

theorem onMaps_id (X T : Full C) : onMaps (𝟙 X) (𝟙 T) = 𝟙 (Mapping X T) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Transform.ext fun _ _ _ => rfl

theorem onMaps_comp (p : Y ⟶ X) (p' : Z ⟶ Y) (q : T ⟶ U) (q' : U ⟶ V) :
    onMaps (p' ≫ p) (q ≫ q') = onMaps p q ≫ onMaps p' q' := rfl

end

def mappings (n : ℕ) : Pairs n ⥤ SSet.{0} where
  obj a := Mapping ((realization n).obj a.1.unop) (value a)
  map f := onMaps ((realization n).map f.1.unop) f.2.hom
  map_id a := (congrArg (fun p => onMaps p (𝟙 (value a))) ((realization n).map_id a.1.unop)).trans
    (onMaps_id _ _)
  map_comp f g := (congrArg (fun p => onMaps p (f.2.hom ≫ g.2.hom))
    ((realization n).map_comp g.1.unop f.1.unop)).trans (onMaps_comp _ _ _ _)

def labels (n : ℕ) : Pairs n ⥤ SSet.{0} where
  obj a := strict (marks a) (value a)
  map f := Geometry.arrow ((input f).strictAction (output f))
  map_id a := congrArg Geometry.arrow (Marking.Hom.strict_id (marks a) (read (value a)))
  map_comp f g := congrArg Geometry.arrow
    ((input g).strict_comp (output f) (input f) (output g))

def projection (n : ℕ) : mappings n ⟶ labels n where
  app a := project (marks a) (value a)
  naturality a b f := by
    change (pre (send (input f)) (value a) ≫ post (completed (marks b)) f.2.hom) ≫
      project (marks b) (value b) = _
    rw [Category.assoc,after,← Category.assoc,before,Category.assoc]
    rfl

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
