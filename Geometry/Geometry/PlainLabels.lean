module
public import Geometry.PlainSubpresheaves

@[expose] public section

/-! # Natural labels on a genuine positive nerve and the comparison at every subobject -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

abbrev nerve (X : SetPre (Augmented.cat W)) := target X.const

def embedding (A : Part X) : domain A ⟶ nerve X :=
  positiveMap (Augmented.forgetMap A.embed.const)

def action {Y : SetPre (Augmented.cat W)} (f : NatMap X Y) : nerve X ⟶ nerve Y :=
  positiveMap (Augmented.forgetMap f.const)

def total (X : SetPre (Augmented.cat W)) : domain (full X) ≅ nerve X where
  hom := embedding _
  inv := positiveMap (Augmented.forgetMap
    (NatMap.const (K := X) (L := (full X).asPre) ⟨fun t => ⟨t,trivial⟩,fun _ _ => rfl⟩))
  hom_inv_id := rfl
  inv_hom_id := rfl

def labels (r : X.obj none → False) (R : Pre (Augmented.cat W)) :
    NatMap X (R.level 0) ≃ (nerve X ⟶ target R) :=
  ((show NatMap X (R.level 0) ≃ (Site.space (full X) R).obj 0 from
    ⟨NatMap.label,Site.Label.flatten,fun _ => rfl,fun _ => rfl⟩).trans
      (vertices (fun t _ => r t) R)).trans (Iso.homCongr (total X) (Iso.refl _))

theorem prescribed {Y : SetPre (Augmented.cat W)} (s : Y.obj none → False)
    (k : Concrete.NoExtra A) (f : NatMap X Y) (l : NatMap Y (R.level 0)) :
    vertices k R ((select R (top A)).app (f.seq l).label) =
      embedding A ≫ action f ≫ labels s R l :=
  rfl

theorem include_embedding (i : Below A B) :
    includePart i ≫ embedding B = embedding A := rfl

end Prescribed
end
end WeakUnits.Geometry.Sites
