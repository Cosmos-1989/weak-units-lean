module
public import WeakUnits.WreathNerve
public import WeakUnits.SiteIso

@[expose] public section

/-! # Reindexing a category in presheaves and its wreath nerve -/
namespace WeakUnits.Interval.Enriched
open Theta Theta.Site
noncomputable section
variable {C D : Cat} (A : Enriched D) (F : Fun C D) (h : ∀ x y, Nonempty (C.hom x y))
/-- Change the indexing site of the arrow presheaf while retaining
the same objects and composition. -/
def reindex : Enriched C where
  connected := h
  Obj := A.Obj
  hom := A.hom.pull F
  src := A.src
  dst := A.dst
  unit := A.unit
  mul := A.mul
  src_unit := A.src_unit
  dst_unit := A.dst_unit
  source := A.source
  target := A.target
  left := A.left
  right := A.right
  assoc := A.assoc
  domain f := A.domain (F.map f)
  codomain f := A.codomain (F.map f)
  id_res f := A.id_res (F.map f)
  mul_res f := A.mul_res (F.map f)

variable {X Y : Shape C}

def lowerPanel (p : (A.reindex F h).Panel X) : A.Panel (F.onShape X) :=
  ⟨p.obj,p.col,p.src,p.dst⟩

def liftPanel (p : A.Panel (F.onShape X)) : (A.reindex F h).Panel X :=
  ⟨p.obj,p.col,p.src,p.dst⟩

theorem lowerPanel_res (g : Hom X Y) (p : (A.reindex F h).Panel Y) :
    A.lowerPanel F h (p.res g) = (A.lowerPanel F h p).res (F.onHom g) := by
  refine Panel.ext (fun _ _ => rfl) fun i => ?_
  let u := (A.reindex F h).pick g i
  exact ((A.lowerPanel F h p).column (F.onHom g) (i := i)
    (fun j => F.map (u j))
    (fun j e => congrArg F.map ((A.reindex F h).picked g e))).symm

/-- Reindexing all slots commutes with forming the wreath nerve.
The auxiliary choices of arrows outside a crossed interval need
not correspond under the site functor. -/
def nerveReindex : SetIso (A.reindex F h).nerve (A.nerve.pull F.slots) where
  to := ⟨A.lowerPanel F h,A.lowerPanel_res F h⟩
  inv := ⟨A.liftPanel F h,fun g p =>
    congrArg (A.liftPanel F h) (A.lowerPanel_res F h g (A.liftPanel F h p)).symm⟩
  left _ := rfl
  right _ := rfl

end
end WeakUnits.Interval.Enriched
