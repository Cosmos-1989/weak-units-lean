module
public import Geometry.PrescribedComponents
public import WeakUnits.TopPairCoproduct

@[expose] public section

/-! # The actual simplicial value at the top globe is a coproduct indexed by lower pairs -/

namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

open Theta.Collapse

abbrev globe (n : ℕ) : (Sites.Shape (theta (n+1)))ᵒᵖ := op (topGlobe (n+1)).obj

abbrev piece (p : TopPair N) : SSet.{0} :=
  Sites.fixed (simplicial T) (topRim n) (TopPair.labelled p a)

abbrev explicitTop := (simplicial (assigned a)).obj (globe n)
abbrev top := (apex a).obj (globe n)

def insert (p : TopPair N) : piece a p ⟶ explicitTop a :=
  Small.rebuild (TopPair.includeAt a p)

def injection (p : TopPair N) : piece a p ⟶ top a :=
  insert a p ≫ (comparison a).hom.app (globe n)

variable {L : SSet.{0}}

theorem extend (v : ∀ p, piece a p ⟶ L) :
    ∃ g : explicitTop a ⟶ L, (∀ p, insert a p ≫ g = v p) ∧
      ∀ h, (∀ p, insert a p ≫ h = v p) → h = g := by
  obtain ⟨q,r,u⟩ := TopPair.universal a (L := fromSet L) (fun p => extract (v p))
  refine ⟨Small.maps _ _ q,fun p => (Small.maps _ _).symm.injective ?_,
    fun h w => (Small.maps _ _).symm.injective ?_⟩
  · exact r p
  exact u (extract h) (fun p => congrArg extract (w p))

def cofan : Cofan (piece a) := Cofan.mk (top a) (injection a)

def glue (v : ∀ p, piece a p ⟶ L) : top a ⟶ L :=
  (comparison a).inv.app (globe n) ≫ (extend a v).choose

theorem glue_fac (v : ∀ p, piece a p ⟶ L) (p) : injection a p ≫ glue a v = v p := by
  unfold injection glue
  rw [Category.assoc,← Category.assoc ((comparison a).hom.app _),Iso.hom_inv_id_app,
    Category.id_comp]
  exact (extend a v).choose_spec.1 p

theorem glue_unique (v : ∀ p, piece a p ⟶ L) (g : top a ⟶ L)
    (h : ∀ p, injection a p ≫ g = v p) : g = glue a v := by
  apply (Iso.eq_inv_comp ((comparison a).app (globe n))).mpr
  exact (extend a v).choose_spec.2 _ (fun p => (Category.assoc _ _ _).symm.trans (h p))

def isCoproduct : IsColimit (cofan a) :=
  Cofan.IsColimit.mk _ (fun t => glue a t.inj) (fun t => glue_fac a t.inj)
    (fun t => glue_unique a t.inj)

def split : top a ≅ ∐ piece a :=
  (isCoproduct a).coconePointUniqueUpToIso (coproductIsCoproduct _)

theorem split_injection (p) :
    injection a p ≫ (split a).hom = Sigma.ι (piece a) p :=
  (isCoproduct a).comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ⟨p⟩

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
