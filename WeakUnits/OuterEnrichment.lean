module
public import WeakUnits.OuterCategory

@[expose] public section

/-! # The category enriched in inner presheaves determined by the spine -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

open Interval Interval.Enriched
variable (s : Spine K) {a b : (homs K).obj y}

theorem idle_pull (f : C.hom x y) (t : K.obj (pt C)) :
    (homs K).res f (idle K y t) = idle K x t :=
  (K.comp _ _ _).trans (congrArg (fun g => K.res g t) ((wreath C).unique _))

theorem entry_pull (f : C.hom x y) (t : K.obj X) (p : Pick y X) (i j h k) :
    (homs K).res f (entry t p i j h k) = entry t (fun u => C.mul f (p u)) i j h k :=
  (K.comp _ _ _).trans (congrArg (fun g => K.res g t) (ray_res _ _ _ _ _ _))

theorem product_pull (f : C.hom x y) (h : dst K a = src K b) :
    (homs K).res f (product s a b) = product s ((homs K).res f a) ((homs K).res f b) := by
  let p := double h
  let t := s.build p
  have r := entry_product s t (fun i => C.mul f (allId y 2 i)) 0 1 2
    (by decide) (by decide) (show 2 ≤ 2 by decide)
  have a₀ : part K y 2 t 0 1 (by decide) (by decide) = a :=
    (part_adj t (0 : Fin 2)).trans (s.col p _)
  have a₁ : part K y 2 t 1 2 (by decide) (by decide) = b :=
    (part_adj t (1 : Fin 2)).trans (s.col p _)
  erw [← entry_pull,← entry_pull,← entry_pull] at r
  exact (congrArg ((homs K).res f) (product_span s h)).trans
    (r.symm.trans (both (product s) (congrArg _ a₀) (congrArg _ a₁)))

variable (u : ∀ x y, Nonempty (C.hom x y))

noncomputable def category (s : Spine K) (u : ∀ x y, Nonempty (C.hom x y)) : Enriched C where
  connected := u
  Obj := K.obj (pt C)
  hom := homs K
  src := src K
  dst := dst K
  unit := idle K _
  mul := product s
  src_unit _ := idle_end _ _
  dst_unit _ := idle_end _ _
  source := product_src s
  target := product_dst s
  left := product_left s
  right := product_right s
  assoc := product_assoc s
  domain := src_res
  codomain := dst_res
  id_res := idle_pull
  mul_res f _ _ := product_pull s f

noncomputable def toPanel (t : K.obj X) : (category s u).Panel X where
  obj := (Strip.read K t).obj
  col := (Strip.read K t).col
  src := (Strip.read K t).left
  dst := (Strip.read K t).right

noncomputable def toStrip (p : (category s u).Panel X) : Strip K X where
  obj := p.obj
  col := p.col
  left := p.src
  right := p.dst

noncomputable def asChain (t : K.obj X) (p : Pick x X) :
    Chain ((category s u).cat x) X.len where
  part := entry t p
  idle i hi := (entry_idle _ _ _ _).trans
    (congrArg (idle K x) (entry_left t p i i (Nat.le_refl _) hi).symm)
  join i j k h l g :=
    ⟨(entry_right t p _ _ _ _).trans (entry_left t p j k l g).symm,
      entry_product s t p i j k h l g⟩

theorem along_eq (t : K.obj X) (p : Pick x X) :
    (toPanel s u t).along p = asChain s u t p := by
  apply Chain.eq_edge
  · intro j
    exact ((toPanel s u t).edge p j).trans ((Strip.on_edge t _ _).symm.trans
      (entry_edge t p j).symm)
  exact ((toPanel s u t).source _ _ _ _ _).trans
    (entry_left t p _ _ _ _).symm

end WeakUnits.Theta.Strings
