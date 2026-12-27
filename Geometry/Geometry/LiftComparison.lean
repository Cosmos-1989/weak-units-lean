module
public import Geometry.LargeLifts

@[expose] public section

/-! # The small lifting tests agree with the Mathlib right lifting class -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Large
open SSet SSet.modelCategoryQuillen
open Tamsamani Tamsamani.Transfer Rezk.Kan
universe u
variable {X Y : Space.{u} 0} {f : Tamsamani.Hom X Y} {K L : SSet.{u}}

variable {P Q : Space.{1} 0} {p : Tamsamani.Hom P Q} {T : Space.{0} 0}

def liftDomain (g : Tamsamani.Hom T P) : lifted T ⟶ nerve P where
  app _ := ↾fun x => g.app x.down
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    exact fun _ => g.nat () (delta d.unop) _

def liftFace (U : Part T) (g : Tamsamani.Hom U.obj P) : (face U : SSet) ⟶ nerve P where
  app _ := ↾fun x => g.app ⟨x.val.down,x.property⟩
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact g.nat (p := ()) (q := ()) () (delta d.unop) ⟨x.val.down,x.property⟩

def lowerDomain (g : lifted T ⟶ nerve P) : Tamsamani.Hom T P where
  app {_ k} x := g.app (op ⦋k⦌) (⟨x⟩ : ULift.{1} (T.pt () k))
  nat {_ _ _ l} _ s x := ConcreteCategory.congr_hom (g.naturality (simplex s).op)
    (⟨x⟩ : ULift.{1} (T.pt () l))

theorem of_all_monos (h : (MorphismProperty.monomorphisms SSet.{1}).rlp (induced p)) :
    Trivial p := by
  rintro ⟨U,V⟩ _ a b w
  have hs : HasLiftingProperty (face V).ι (induced p) := h _ (by infer_instance)
  have s : CommSq (liftFace V a) (face V).ι (induced p) (liftDomain b) := by
    constructor
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact app_eq (n := 0) (p := ()) (k := k.unop.len) w ⟨x.val.down,x.property⟩
  refine ⟨lowerDomain s.lift,?_,?_⟩
  · apply Tamsamani.Hom.ext
    intro z k x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_left (op ⦋k⦌))
      ⟨ULift.up x.val,x.property⟩
  apply Tamsamani.Hom.ext
  intro z k x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_right (op ⦋k⦌))
    (⟨x⟩ : ULift.{1} (U.pt () k))

theorem trivial_iff : Trivial p ↔
    (MorphismProperty.monomorphisms SSet.{1}).rlp (induced p) :=
  ⟨all_monos,of_all_monos⟩

theorem boundaries_iff : Trivial p ↔ I.rlp (induced p) := by
  rw [trivial_iff,SSet.rlp_monomorphisms]

end Large
end
end WeakUnits.Geometry
