module
public import Geometry.InjectiveDiagrams
public import Geometry.SmallZeroType
public import WeakUnits.KanMappingSpaces
public import WeakUnits.MarkedLift

@[expose] public section

/-! # Mapping spaces of simplicial presheaves with the pointwise tensor -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Pasting (Arrow simplex)
open MonoidalCategory
variable {K L : SSet.{0}} {U : Pasting.Simp}

def tensor (F : Full C) (K : SSet.{0}) : Full C where
  obj i := F.obj i ⊗ K
  map d := F.map d ▷ K
  map_id i := by rw [F.map_id,id_whiskerRight]
  map_comp d e := by rw [F.map_comp,comp_whiskerRight]

def tensorMap (a : F ⟶ G) (b : K ⟶ L) : tensor F K ⟶ tensor G L where
  app i := a.app i ⊗ₘ b
  naturality i j d := by
    change (F.map d ▷ K) ≫ (a.app j ⊗ₘ b) = (a.app i ⊗ₘ b) ≫ (G.map d ▷ L)
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,a.naturality]

def applyFamily (p : Pasting.Map U (X.maps Y)) : Transform (X.tensor U) Y where
  val x :=
    { app := fun {n} t => ((p.app t.2).val x).app (t.1,Arrow.ident n)
      natural := by
        intro m n u t
        exact (congrArg (fun q : Transform (X.tensor (simplex m)) Y =>
          (q.val x).app (m := m) ((X.obj x).act u t.1,Arrow.ident m))
          (p.natural u t.2)).trans (((p.app t.2).val x).natural u (t.1,Arrow.ident n)) }
  natural {_ _ n} f t := (p.app t.2).natural f (n := n) (t.1,Arrow.ident n)

def formFamily (q : Transform (X.tensor U) Y) : Pasting.Map U (X.maps Y) where
  app s := (X.vary ⟨fun u => U.act u s,fun u v => (U.comp u v s).symm⟩).thenMap q
  natural u t := Transform.ext fun x k a =>
    congrArg (fun z => (q.val x).app (m := k) (a.1,z)) (U.comp a.2 u t)

def families (X Y : Pre C) (U : Pasting.Simp) :
    Pasting.Map U (X.maps Y) ≃ Transform (X.tensor U) Y where
  toFun := applyFamily
  invFun := formFamily
  left_inv p := Pasting.Map.ext fun t => Transform.ext fun x m a =>
    congrArg (fun q : Transform (X.tensor (simplex m)) Y =>
      (q.val x).app (m := m) (a.1,Arrow.ident m)) (p.natural a.2 t)
  right_inv q := Transform.ext fun x n a =>
    congrArg (fun z => (q.val x).app (m := n) (a.1,z)) (U.ident a.2)

abbrev Mapping (F G : Full C) := diagram ((read F).maps (read G))

def pre (a : F ⟶ G) (H : Full C) : Mapping G H ⟶ Mapping F H :=
  arrow ((readMap a).into (read H))

def post (F : Full C) (a : G ⟶ H) : Mapping F G ⟶ Mapping F H :=
  arrow ((readMap a).out (read F))

def represent (F G : Full C) (K : SSet.{0}) : (K ⟶ Mapping F G) ≃ (tensor F K ⟶ G) :=
  ((Small.maps K (Mapping F G)).symm.trans (families _ _ _)).trans (maps (tensor F K) G)

theorem parameter (f : K ⟶ Mapping F G) (g : L ⟶ K) :
    represent F G L (g ≫ f) = tensorMap (𝟙 F) g ≫ represent F G K f := rfl

theorem precompose (f : K ⟶ Mapping G H) (a : F ⟶ G) :
    represent F H K (f ≫ pre a H) = tensorMap a (𝟙 K) ≫ represent G H K f := rfl

theorem postcompose (f : K ⟶ Mapping F G) (a : G ⟶ H) :
    represent F H K (f ≫ post F a) = represent F G K f ≫ a := rfl

theorem Fibrant.mapping (k : Fibrant G) (F : Full C) : SSet.KanComplex (Mapping F G) :=
  Small.kan (Positive.Entire.mapping_kan _ ((fibrant_iff _).mp k))

def vertices (F G : Full C) : (F ⟶ G) ≃ (Mapping F G) _⦋0⦌ where
  toFun a := (readMap a).plain
  invFun x := maps F G (Transform.forget x)
  left_inv a := (maps F G).apply_symm_apply a
  right_inv := Transform.plain_forget

end Sites

end
end WeakUnits.Geometry
