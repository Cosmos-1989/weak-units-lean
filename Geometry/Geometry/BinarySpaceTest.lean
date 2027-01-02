module
public import Geometry.InertBinaryTheorem
public import Geometry.BinaryShapeSquares
public import Geometry.UniversalDeformation
public import Geometry.AcyclicLifting
public import WeakUnits.PureBinarySections

@[expose] public section

/-! # Mapping spaces for the actual binary inclusion on the unaugmented pure site -/
namespace WeakUnits.Geometry.BinarySpace
open CategoryTheory Opposite Sites
open Theta.Positive.PureSite
open Theta.Positive.PureSite.Direct (trees globe inert active lower pair)
open Sites.Diagrams.Families (tensorValue tensorMap)
attribute [local instance 1500] CategoryTheory.CategoryStruct.toQuiver
noncomputable section
variable {n : ℕ}

/-- The unaugmented positive category of pure trees. -/
abbrev TreeSite (n : ℕ) := Pos (trees n (Direct.positive n)).arrows
abbrev Values (n : ℕ) := PositiveDiagram (trees n (Direct.positive n)).arrows
abbrev Pieces (z : TreeSite n) := Subfunctor (CategoryTheory.yoneda.obj z)

variable {z : TreeSite n}

/-- The common i-globe is the intersection of the two n-globes. Their
pushout identifies these two inclusions as all the inert top faces. -/
def BinarySquare (i : Fin n) (z : TreeSite n) : Prop :=
  ∃ (a b : TreeSite n) (s t : a ⟶ b) (u : Fin 2 → (b ⟶ z)),
    globe n a.val ∧ Theta.Positive.Rect.maximal n a.val i.val ∧
    b.val = Direct.disk n ∧ inert n s.val ∧ inert n t.val ∧
    Function.Injective u ∧ (∀ p : b ⟶ z, inert n p.val ↔ ∃ j, u j = p) ∧
    BicartesianSq s t (u 0) (u 1)

/-- All maps factoring through an inert globe, including its boundary. -/
def spine (z : TreeSite n) : Pieces z where
  obj x := {f | ∃ (y : TreeSite n) (a : x.unop ⟶ y) (b : y ⟶ z),
    globe n y.val ∧ inert n b.val ∧ a ≫ b = f}
  map := by
    rintro x y f _ ⟨u,a,b,g,i,rfl⟩
    exact ⟨u,f.unop ≫ a,b,g,i,Category.assoc _ _ _⟩

/-- The core enlarged by every section whose source has dimension below n. -/
def Region (R : Pieces z) : Prop :=
  ∀ (x : TreeSite n) (f : x ⟶ z),
    f ∈ R.obj (op x) ↔ f ∈ (spine z).obj (op x) ∨ lower n x.val

abbrev discrete := CategoryTheory.Functor.const (C := Type) SimplexCategoryᵒᵖ

abbrev inclusion (R : Pieces z) : R.toFunctor ⋙ discrete ⟶
    CategoryTheory.yoneda.obj z ⋙ discrete :=
  Functor.whiskerRight R.ι discrete

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- Weak equivalences of simplicial sets tested against Kan complexes. -/
def Weak {K L : SSet.{0}} (f : K ⟶ L) : Prop :=
  ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (MonoidalClosed.pre f).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- Restriction has the lifting property for all relative parameters. -/
def Extends {F G : Values n} (v : F ⟶ G) (T : Values n) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L), Mono i →
    ∀ (p : tensorValue G K ⟶ T) (q : tensorValue F L ⟶ T),
      tensorMap v (𝟙 K) ≫ p = tensorMap (𝟙 F) i ≫ q →
      ∃ u : tensorValue G L ⟶ T, tensorMap (𝟙 G) i ≫ u = p ∧ tensorMap v (𝟙 L) ≫ u = q

/-- Injective fibrancy plus the Segal condition for every pure tree. -/
def Local (T : Values n) : Prop :=
  (∀ {F G : Values n} (i : F ⟶ G), Mono i → (∀ x, Weak (i.app x)) →
    ∀ p : F ⟶ T, ∃ q : G ⟶ T, i ≫ q = p) ∧
  ∀ z : TreeSite n, Extends (inclusion (spine z)) T

/-- The restriction between the two represented mapping spaces is a
trivial fibration and a homotopy equivalence. Its geometric realization
is a homotopy equivalence with contractible point fibres. -/
def Geometric {F G : Values n} (v : F ⟶ G) (T : Values n) : Prop :=
  ∃ (X Y : SSet.{0}) (r : X ⟶ Y)
    (p : ∀ K : SSet.{0}, (K ⟶ X) ≃ (tensorValue G K ⟶ T))
    (q : ∀ K : SSet.{0}, (K ⟶ Y) ≃ (tensorValue F K ⟶ T)),
    SSet.KanComplex X ∧ SSet.KanComplex Y ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L) (f : L ⟶ X),
      p K (i ≫ f) = tensorMap (𝟙 G) i ≫ p L f) ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L) (f : L ⟶ Y),
      q K (i ≫ f) = tensorMap (𝟙 F) i ≫ q L f) ∧
    (∀ {K : SSet.{0}} (f : K ⟶ X), q K (f ≫ r) = tensorMap v (𝟙 K) ≫ p K f) ∧
    (∀ {K L : SSet.{0}} (i : K ⟶ L), Mono i → HasLiftingProperty i r) ∧
    Weak r ∧ (∃ s, paths (𝟙 X) (r ≫ s) ∧ paths (𝟙 Y) (s ≫ r)) ∧
    (∃ E : ContinuousMap.HomotopyEquiv (SSet.toTop.obj X) (SSet.toTop.obj Y),
      E.toFun = (SSet.toTop.map r).hom) ∧
    ∀ y, ContractibleSpace ((SSet.toTop.map r).hom ⁻¹' {y})

open Theta.Site Theta.Positive
open Inert (face restrictTo represent noExtra onDisk)

private theorem binary_square (i : Fin n) : BinarySquare i (Inert.shape i) := by
  refine ⟨Gluing.joint i,Gluing.summit n,Gluing.leg i true,Gluing.leg i false,
    Gluing.port i,(Direct.globe_iff n _).mpr (Theta.Disks.pair n i).isLow,
    Binary.dimension n i,(Direct.disk_eq n).symm,
    (Direct.inert_iff n _).mpr (Binary.rim_inert n i true),
    (Direct.inert_iff n _).mpr (Binary.rim_inert n i false),?_,?_,Gluing.pure_square i⟩
  · exact fun _ _ e => Binary.input_injective n i (congrArg Subtype.val e)
  intro p
  constructor
  · intro hp
    obtain ⟨j,hj⟩ := Binary.all_inputs n i p.val ((Direct.inert_iff n _).mp hp)
    exact ⟨j,Subtype.ext hj⟩
  rintro ⟨j,rfl⟩
  exact (Direct.inert_iff n _).mpr (Binary.input_inert n i j)

private theorem spine_eq (z : TreeSite n) :
    spine z = face (x := z) ((system n).core (some z)) := by
  apply Subfunctor.ext
  funext x
  apply Set.ext
  intro f
  change _ ↔ ((system n).core (some z)).has (x := some x.unop) f
  erw [← Direct.faces_eq (n := n) (some z)]
  constructor
  · rintro ⟨y,a,b,h,k,e⟩
    exact ⟨some y,a,b,⟨h,k⟩,e⟩
  rintro ⟨(_|y),a,b,⟨h,k⟩,e⟩
  · cases b
  exact ⟨y,a,b,h,k,e⟩

/-- Recover the represented lifting test from the square on actual presheaves. -/
private theorem mapping_lift {x : TreeSite n}
    (A : Part (yo (C := siteCat n) (some x))) (T : Values n)
    (h : Extends (inclusion (face (x := x) A)) T) :
    Small.Trivial (restrictTo (top A) T) := by
  intro K L i m
  constructor
  intro p q s
  have e := congrArg (represent (noExtra A) T K) s.w
  obtain ⟨u,l,r⟩ := h i m (onDisk x T K p) (represent (noExtra A) T L q) e
  refine ⟨⟨(onDisk x T L).symm u,?_,?_⟩⟩
  · apply (onDisk x T K).injective
    erw [Inert.onDisk_param,Equiv.apply_symm_apply]
    exact l
  apply (represent (noExtra A) T L).injective
  erw [Inert.onDisk_restrict,Equiv.apply_symm_apply]
  exact r

private theorem segal {T : Values n} (h : Local T) :
    Theta.SegalFibrant (system n) (Augmented.presheaf (readPositive T)) := by
  refine ⟨Augmented.extend_fibrant ((Inert.inj_iff T).mp h.1),?_⟩
  intro x
  apply (exact_mapping _).mp
  cases x with
  | none =>
    have e : (system n).core none = full _ := by
      apply Theta.Site.Part.ext
      intro y f
      exact ⟨fun _ => trivial,fun _ => (system n).subglobe ((system n).spec (x := y) (z := none) f).2.1 trivial⟩
    rw [e]
    exact Exact.refl _ _
  | some x =>
    have p : Extends (inclusion (spine (n := n) x)) T := h.2 x
    erw [spine_eq] at p
    have w : Pasting.TrivialFibration
        (select (Augmented.presheaf (readPositive T)) (top ((system n).core (some x)))) :=
      (Small.trivial_iff _).mp (mapping_lift (n := n) (x := x) _ T p)
    exact ⟨top _,fun j => (select_lifts _ _ j).mp (w j)⟩

private theorem region (i : Fin n) : Region (n := n) (Inert.regionAt i) := by
  intro x f
  erw [spine_eq]
  exact (Inert.mem f).trans (or_congr Iff.rfl (Direct.lower_iff n _).symm)

private theorem only_region (i : Fin n) (R : Pieces (n := n) (Inert.shape i))
    (h : Region R) : R = Inert.regionAt i := by
  apply Subfunctor.ext
  funext x
  exact Set.ext fun f => (h x.unop f).trans ((region i x.unop f).symm)

private theorem geometric (i : Fin n) (T : Values n) (h : Local T) :
    Geometric (inclusion (n := n) (Inert.regionAt i)) T := by
  let A := Concrete.domain i
  let x := Inert.shape i
  let r := restrictTo (top A) T
  have k := segal h
  have ht : Small.Trivial r := Inert.binary_trivial i T h.1 ((Inert.pure_test T h.1).mpr k)
  have w := Small.trivial_weak r ht
  have u : Pasting.TrivialFibration (extract r) := (Small.trivial_iff r).mp ht
  refine ⟨Inert.allMaps x T,Inert.Mapping A T,r,onDisk x T,represent (noExtra A) T,
    Small.kan (space_kan k.injective _),Small.kan (space_kan k.injective _),?_,?_,?_,
    fun j m => ht j m,w,Small.equivalence.mpr (Pasting.HEquiv.of_trivial u),
    Small.weak_realization _ w,(Fibrewise.universal u).fibres⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  exact fun _ => rfl

/-- For n = 4 this covers all four binary products in Lemma 12.2.
The displayed map of mapping spaces represents restriction on all families. -/
theorem lemma_12_2 (n : ℕ) (i : Fin n) :
    ∃ z : TreeSite n, z.val = pair n i ∧ BinarySquare i z ∧
      (∃! R : Pieces z, Region R) ∧
      ∀ R : Pieces z, Region R →
        (∀ (x : TreeSite n) (f : x ⟶ z), f ∈ R.obj (op x) ↔ ¬ active n f.val) ∧
        Mono (inclusion R) ∧
        ∀ T : Values n, Local T → Extends (inclusion R) T ∧ Geometric (inclusion R) T := by
  refine ⟨Inert.shape i,(Direct.pair_eq n i).symm,binary_square i,⟨_,region i,only_region i⟩,?_⟩
  intro R h
  erw [only_region i R h]
  refine ⟨?_,Inert.inclusion_mono _,?_⟩
  · intro x f
    change (Concrete.domain i).has (x := some x) f ↔ _
    exact (iff_of_eq (congrArg (fun A => Theta.Site.Part.has A (x := some x) f)
        (Binary.proper i).symm)).trans
      (((system n).proper_iff (x := some x) (z := Binary.pos i) f).trans
        (not_congr (Direct.active_iff n f.val).symm))
  intro T t
  exact ⟨fun j m => @Inert.binary_local _ i T t.1 ((Inert.pure_test T t.1).mpr (segal t)) _ _ j m,
    geometric i T t⟩

end
end WeakUnits.Geometry.BinarySpace
