module
public import Geometry.ParallelInputPairs

@[expose] public section

/-! # Maps between the fixed-boundary fibres over moving parallel pairs -/
namespace WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Collapse
open StrictTower StrictTower.Globes.Boundary Unital
noncomputable section
open SSet
open Prescribed (globe)
theorem attached_proj {P : Input} {p : Ends P.obj.left.val}
    {i : display P p} (u : Attached P p i) :
    i ≫ (right.app P).app (globe 3) = (complex (label P) p.pair).ι := by
  cases u with
  | mk a l h p => exact Prescribed.projection a p.pair

theorem attached_map {P Q : Input} {p : Ends P.obj.left.val} {q : Ends Q.obj.left.val}
    {i : display P p} {j : display Q q} (u : Attached P p i) (v : Attached Q q j)
    (w : P ⟶ Q) (h : p.map w.hom.left = q) :
    ∃ g : domain P p ⟶ domain Q q, i ≫ (spaces.map w).app (globe 3) = g ≫ j := by
  cases u with
  | @mk B T a l a₀ p =>
    cases v with
    | @mk B' U b m b₀ q =>
      let g : (strict 3).Hom B B' := w.hom.left
      obtain ⟨z,r⟩ := (transformations T U).surjective w.hom.right
      have e : a.thenMap (z.pull (Reduction.top 3).i) =
          ((StrictTower.shapes 3).map g).const.thenMap b := by
        apply (transformations (N (n := 3) B).const (U.pull (Reduction.top 3).i)).injective
        refine Eq.trans ?_ w.hom.w.symm
        exact congrArg (fun y : simplicial T ⟶ simplicial U =>
          transform a ≫ (restrictAlong (Reduction.top 3).i).map y) r
      have ew : forget.map w = arrowOf a b ((StrictTower.shapes 3).map g).const z e :=
        Comma.hom_ext _ _ rfl r.symm
      have k : spaces.map w = Prescribed.change a b _ z e := congrArg Label.change ew
      have through (t : TopPair (N (n := 3) B'))
          (d : p.pair.map ((StrictTower.shapes 3).map g) = t) :
          ∃ f : Prescribed.piece a p.pair ⟶ Prescribed.piece b t,
            Prescribed.injection a p.pair ≫ (spaces.map w).app (globe 3) =
              f ≫ Prescribed.injection b t := by
        subst t
        rw [k]
        exact ⟨_,Prescribed.injection_natural a b _ z e p.pair⟩
      exact through q.pair ((p.change g).symm.trans (congrArg Ends.pair h))

variable (P : Index)

def insert : display P.input P.ends :=
  (coordinates (frames P.input).choose_spec P.ends).choose

theorem attached : Attached P.input P.ends (insert P) :=
  (coordinates (frames P.input).choose_spec P.ends).choose_spec.1

instance : Mono (insert P) := by
  have h := attached_proj (attached P)
  have hl : Mono (complex (label P.input) P.ends.pair).ι := inferInstance
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hl h

def cells : π₀ (domain P.input P.ends) ≃ Points P :=
  (coordinates (frames P.input).choose_spec P.ends).choose_spec.2.choose

theorem reads (v : (domain P.input P.ends) _⦋0⦌) :
    (Globes.globular 4 4).read (((left.app P.input).app (globe 3)).app (op ⦋0⦌)
      ((insert P).app (op ⦋0⦌) v)) = (cells P (π₀.mk v)).val :=
  (coordinates (frames P.input).choose_spec P.ends).choose_spec.2.choose_spec v

end
end WeakUnits.Geometry.Sites.Skeleton.Enriched.Diagram
