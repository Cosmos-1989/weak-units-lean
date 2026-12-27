module
public import Geometry.InvertibleSource

@[expose] public section

/-! # Relative interval homotopies along maps lifting against monomorphisms -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

def bits : SSet.{u} where
  obj _ := ULift.{u} (Fin 2)
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

def sides (Z : SSet.{u}) : bits ⊗ Z ⟶ interval ⊗ Z where
  app _ := ↾fun x => (⟨fun _ => x.1.down⟩, x.2)
  naturality _ _ _ := rfl

instance (Z : SSet.{u}) : Mono (sides Z) := by
  rw [NatTrans.mono_iff_mono_app]
  intro a
  apply (mono_iff_injective _).mpr
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  exact Prod.ext (ULift.ext (congrFun (congrArg ULift.down (congrArg Prod.fst h)) 0))
    (by have hy := congrArg Prod.snd h; exact hy)

def endBits (Z : SSet.{u}) (i : Fin 2) : Z ⟶ bits ⊗ Z where
  app _ := ↾fun z => (⟨i⟩,z)
  naturality _ _ _ := rfl

def ends (f g : Z ⟶ X) : bits ⊗ Z ⟶ X where
  app a := ↾fun x => (if x.1.down = 0 then f else g).app a x.2
  naturality a b t := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i,z⟩
    exact ConcreteCategory.congr_hom ((if i.down = 0 then f else g).naturality t) z

def forgetBit (Z : SSet.{u}) : interval ⊗ Z ⟶ Z where
  app _ := ↾fun z => z.2
  naturality _ _ _ := rfl

theorem relative_interval (h : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {f g : Z ⟶ X} (e : f ≫ p = g ≫ p) :
    ∃ t : interval ⊗ Z ⟶ X, atBit _ 0 ≫ t = f ∧ atBit _ 1 ≫ t = g ∧
      t ≫ p = forgetBit _ ≫ f ≫ p := by
  let _ := h (sides Z) (show Mono _ from inferInstanceAs (Mono (sides Z)))
  have s : CommSq (ends f g) (sides Z) p (forgetBit _ ≫ f ≫ p) := by
    constructor
    ext a z
    change p.app a ((if z.1.down = 0 then f else g).app a z.2) = p.app a (f.app a z.2)
    split
    · rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.symm a) z.2
  refine ⟨s.lift,?_,?_,s.fac_right⟩
  · exact congrArg (endBits Z 0 ≫ ·) s.fac_left
  · exact congrArg (endBits Z 1 ≫ ·) s.fac_left

theorem over_related (h : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {f g : Z ⟶ X} (e : f ≫ p = g ≫ p) : Related f g := by
  obtain ⟨t,l,r,-⟩ := relative_interval h e
  exact ⟨t,l,r⟩

theorem related_post {f g : X ⟶ Y} (h : Related f g) (i : Y ⟶ Z) :
    Related (f ≫ i) (g ≫ i) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨t ≫ i,(Category.assoc ..).symm,(Category.assoc ..).symm⟩

theorem related_pre {f g : X ⟶ Y} (h : Related f g) (i : Z ⟶ X) :
    Related (i ≫ f) (i ≫ g) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨interval ◁ i ≫ t,rfl,rfl⟩

theorem trivial_inverses (h : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (s : Y ⟶ X) (e : s ≫ p = 𝟙 _) : Inverses p s :=
  ⟨over_related h (by rw [Category.id_comp,Category.assoc,e,Category.comp_id]),
    by rw [e]; exact ⟨forgetBit _,rfl,rfl⟩⟩

end
end WeakUnits.Geometry.Joyal
