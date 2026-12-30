module
public import Geometry.LabelledLowerSpan

@[expose] public section

/-! # Simultaneous variation of labels, targets and parallel three-cells -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
open SSet
open Prescribed (globe)
structure Index where
  input : Input
  ends : Ends input.obj.left.val

abbrev Morphism (P Q : Index) :=
  {w : P.input ⟶ Q.input // P.ends.map w.hom.left = Q.ends}

instance : Category Index where
  Hom := Morphism
  id P := ⟨𝟙 _,Ends.ext fun _ => (Globes.cells 3 3).ident _⟩
  comp {P Q R} f g := ⟨f.val ≫ g.val,by
    refine Eq.trans ?_ g.property
    refine Eq.trans ?_ (congrArg (fun p => Ends.map p g.val.hom.left) f.property)
    exact Ends.ext fun _ => (Globes.cells 3 3).comp f.val.hom.left g.val.hom.left _⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g t := Subtype.ext (Category.assoc f.val g.val t.val)

def basePoint : Index ⥤ Input where
  obj := Index.input
  map f := f.val

abbrev domain (P : Input) (p : Ends P.obj.left.val) : SSet.{0} :=
  (complex (label P) p.pair : SSet)

abbrev cellSpace (P : Input) := (spaces.obj P).obj (globe 3)

abbrev Points (P : Index) := Between (boundary P.input) P.ends

abbrev display (P : Input) (p : Ends P.obj.left.val) :=
  domain P p ⟶ cellSpace P

inductive Attached : ∀ (P : Input) (p : Ends P.obj.left.val), display P p → Prop where
  | mk {B : (strict 3).Obj} {T : Pre (theta 4)}
      (a : Transform (N (n := 3) B).const (T.pull (Reduction.top 3).i))
      (l : SegalFibrant (Support.thetaSystem 4) T) (h : (topRim 3).ZeroFibres T) (p : Ends B) :
      Attached (point a l h) p (Prescribed.injection a p.pair)

theorem coordinates {P : Input} {s : Frame P} (h : Standard P s)
    (p : Ends P.obj.left.val) :
    ∃ m : display P p, Attached P p m ∧
      ∃ e : π₀ (domain P p) ≃ Between s p, ∀ v,
        (Globes.globular 4 4).read ((left.app P).app (globe 3) |>.app (op ⦋0⦌)
          (m.app (op ⦋0⦌) v)) = (e (π₀.mk v)).val := by
  cases h with
  | mk a l h =>
    exact ⟨_,.mk a l h p,fibre a l h p,vertex a l h p⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
