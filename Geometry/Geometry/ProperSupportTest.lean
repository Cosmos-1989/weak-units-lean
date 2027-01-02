module
public import Geometry.ProperFaceTheorem
public import WeakUnits.IntrinsicTrees

@[expose] public section

/-! # Proper support on Θₙ and the represented mapping spaces -/
namespace WeakUnits.Geometry.ProperSupport
open CategoryTheory Opposite MonoidalClosed Sites
open Theta (theta)
-- Use the same underlying quiver as the standalone category definitions.
attribute [local instance 1500] CategoryTheory.CategoryStruct.toQuiver
open Theta.Positive.PureSite.Direct (globe active inert)
noncomputable section
variable {n : ℕ} {C : Theta.Cat} {t : Shape (theta n)}

abbrev Pieces (t : Shape (theta n)) := Subfunctor (CategoryTheory.yoneda.obj t)

/-- The Segal core consists exactly of sections carried by inert globes. -/
def Core (A : Pieces t) : Prop :=
  ∀ (x : Shape (theta n)) (f : x ⟶ t), f ∈ A.obj (op x) ↔
    ∃ (y : Shape (theta n)) (a : x ⟶ y) (b : y ⟶ t),
      globe n y ∧ inert n b ∧ a ≫ b = f

/-- The chosen support is initial among all factorizations through an
embedded subpasting. Membership in J means exactly that this support
is smaller than the target, equivalently that the section is nonactive. -/
def Region (J : Pieces t) : Prop :=
  ∀ (x : Shape (theta n)) (f : x ⟶ t),
    (f ∈ J.obj (op x) ↔ ¬ active n f) ∧
    ∃ (y : Shape (theta n)) (a : x ⟶ y) (b : y ⟶ t),
      active n a ∧ inert n b ∧ a ≫ b = f ∧ (f ∈ J.obj (op x) ↔ y ≠ t) ∧
      ∀ (z : Shape (theta n)) (u : x ⟶ z) (v : z ⟶ t), inert n v → u ≫ v = f →
        ∃! d : y ⟶ z, inert n d ∧ a ≫ d = u ∧ d ≫ v = b

abbrev discrete := CategoryTheory.Functor.const (C := Type) SimplexCategoryᵒᵖ

abbrev inclusion (J : Pieces t) : J.toFunctor ⋙ discrete ⟶
    CategoryTheory.yoneda.obj t ⋙ discrete :=
  Functor.whiskerRight J.ι discrete

/-- For the core test write the entire representable as its top subobject. -/
abbrev toTop (A : Pieces t) : A.toFunctor ⋙ discrete ⟶
    (⊤ : Pieces t).toFunctor ⋙ discrete :=
  Functor.whiskerRight (Subfunctor.homOfLe (show A ≤ ⊤ from le_top)) discrete

def paths {K L : SSet.{0}} (a b : K ⟶ L) :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g)) a b

/-- Weak equivalences of simplicial sets tested against Kan complexes. -/
def Weak {K L : SSet.{0}} (f : K ⟶ L) : Prop :=
  ∀ Z : SSet.{0}, SSet.KanComplex Z →
    let p := (MonoidalClosed.pre f).app Z
    ∃ q, paths (𝟙 _) (p ≫ q) ∧ paths (𝟙 _) (q ≫ p)

/-- Restriction has the lifting property for all relative parameters. -/
def Extends {F G : Full C} (v : F ⟶ G) (T : Full C) : Prop :=
  ∀ {K L : SSet.{0}} (i : K ⟶ L), Mono i →
    ∀ (p : tensor G K ⟶ T) (q : tensor F L ⟶ T),
      tensorMap v (𝟙 K) ≫ p = tensorMap (𝟙 F) i ≫ q →
      ∃ u : tensor G L ⟶ T, tensorMap (𝟙 G) i ≫ u = p ∧ tensorMap v (𝟙 L) ≫ u = q

/-- Injective fibrancy and the Segal test on all cores. -/
def Local (T : Full (theta n)) : Prop :=
  (∀ {F G : Full (theta n)} (i : F ⟶ G), Mono i → (∀ x, Weak (i.app x)) →
    ∀ p : F ⟶ T, ∃ q : G ⟶ T, i ≫ q = p) ∧
  ∀ (z : Shape (theta n)) (A : Pieces z), Core A → Extends (toTop A) T

/-- The restriction between the two represented mapping spaces is a
trivial fibration and a homotopy equivalence. Its geometric realization
is a homotopy equivalence with contractible point fibres. -/
def Geometric {F G : Full C} (v : F ⟶ G) (T : Full C) : Prop :=
  ∃ (X Y : SSet.{0}) (r : X ⟶ Y)
    (p : ∀ K : SSet.{0}, (K ⟶ X) ≃ (tensor G K ⟶ T))
    (q : ∀ K : SSet.{0}, (K ⟶ Y) ≃ (tensor F K ⟶ T)),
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

open Theta.Support (thetaSystem)
open Theta.Positive.PureSite.Direct (globe_iff inert_iff active_iff)

private theorem core (z : Shape (theta n)) : Core (ProperFaces.Sc (thetaSystem n) z) := by
  intro x f
  refine ((thetaSystem n).core_iff f).trans ?_
  constructor
  · rintro ⟨y,a,b,g,i,e⟩
    exact ⟨y,a,b,(globe_iff n y).mpr g,(inert_iff n b).mpr i,e⟩
  rintro ⟨y,a,b,g,i,e⟩
  exact ⟨y,a,b,(globe_iff n y).mp g,(inert_iff n b).mp i,e⟩

private theorem region (t : Shape (theta n)) : Region (ProperFaces.J (thetaSystem n) t) := by
  intro x f
  let S := thetaSystem n
  obtain ⟨a,b,e⟩ := S.spec f
  refine ⟨(S.proper_iff f).trans (not_congr (active_iff n f).symm),
    S.image f,S.principal f,S.embed f,(active_iff n _).mpr a,(inert_iff n _).mpr b,e,?_,?_⟩
  · change S.size (S.image f) < S.size t ↔ S.image f ≠ t
    exact ⟨fun h eq => (Nat.ne_of_lt h) (congrArg S.size eq),
      fun h => Nat.lt_of_le_of_ne (S.image_le f) (fun eq => h (S.rigid b eq).1)⟩
  intro z u v i r
  obtain ⟨d,j,l,k,c⟩ := S.least a b ((inert_iff n v).mp i) (e.trans r.symm)
  exact ⟨d,⟨(inert_iff n _).mpr j,l,k⟩,fun _ p => c _ p.2.2⟩

private theorem only_region (J : Pieces t) (h : Region J) :
    J = ProperFaces.J (thetaSystem n) t := by
  apply Subfunctor.ext
  funext x
  exact Set.ext fun f => (h x.unop f).1.trans ((region t x.unop f).1.symm)

private theorem lifting {F G T : Full C} {v : F ⟶ G} (h : Extends v T) :
    Small.Trivial (Sites.pre v T) := by
  intro K L i m
  constructor
  intro p q s
  have w := congrArg (represent F T K) s.w
  rw [precompose,parameter] at w
  obtain ⟨u,l,r⟩ := h i m _ _ w
  refine ⟨⟨(represent G T L).symm u,?_,?_⟩⟩
  · apply (represent G T K).injective
    rw [parameter,Equiv.apply_symm_apply,l]
  apply (represent F T L).injective
  rw [precompose,Equiv.apply_symm_apply,r]

private theorem local_of_core {T : Full (theta n)} (h : Local T) :
    SegalSpace.Local (thetaSystem n) T := by
  refine ⟨h.1,fun z => ?_⟩
  exact lifting (h.2 z _ (core z))

private theorem geometric {F G T : Full (theta n)} {v : F ⟶ G}
    (a : PastingStep.Tested v) (k : SegalSpace.Local (thetaSystem n) T) :
    Geometric v T := by
  have w := a.segalTest T k
  refine ⟨Mapping G T,Mapping F T,Sites.pre v T,represent G T,represent F T,
    Fibrant.mapping k.1 G,Fibrant.mapping k.1 F,?_,?_,?_,fun i m => a.lifting T k i m,w,
    (SegalSpace.tested v).mp a.segalTest T k,
    Small.weak_realization _ w,(a.deformation T k).fibres⟩
  · exact fun _ f => parameter f _
  · exact fun _ f => parameter f _
  · exact fun f => precompose f _

/-- Lemma 5.1 on the full wreath category in every dimension. -/
theorem lemma_5_1 (n : ℕ) (t : Shape (theta n)) (h : ¬ globe n t) :
    (∀ z : Shape (theta n), ∃! A : Pieces z, Core A) ∧
    (∃! J : Pieces t, Region J) ∧
    ∀ J : Pieces t, Region J →
      Mono (inclusion J) ∧
      ∀ T : Full (theta n), Local T → Extends (inclusion J) T ∧ Geometric (inclusion J) T := by
  refine ⟨?_,⟨_,region t,only_region⟩,?_⟩
  · intro z
    refine ⟨_,core z,?_⟩
    intro A a
    apply Subfunctor.ext
    funext x
    exact Set.ext fun f => (a x.unop f).trans (core z x.unop f).symm
  intro J j
  rw [only_region J j]
  have p := (ProperFaces.lemma_5_1 (mt (globe_iff n t).mpr h)).2.2.2.1
  refine ⟨p.mono,?_⟩
  intro T a
  have k := local_of_core a
  exact ⟨fun i m => @Inert.extends_of_pre _ _ _ _ _ (p.lifting T k) _ _ i m,geometric p k⟩

end
end WeakUnits.Geometry.ProperSupport
