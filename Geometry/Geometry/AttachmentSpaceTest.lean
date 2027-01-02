module
public import Geometry.FreeTowerPushouts
public import Geometry.ProperFaceTheorem
public import WeakUnits.IntrinsicTrees
public import WeakUnits.ComputadTruncations
public import WeakUnits.GlobularReductions

@[expose] public section

/-! # Every pushout comparing one stage of the free nerve on Θ₄ -/
namespace WeakUnits.Geometry.AttachmentSpace
open CategoryTheory Opposite MonoidalClosed Sites
open Theta (theta)
open Theta.Positive.PureSite.Direct (globe active inert)
attribute [local instance 1500] CategoryTheory.CategoryStruct.toQuiver
noncomputable section
variable {n : ℕ} {C : Theta.Cat} {t : Shape (theta n)}

abbrev Pieces (t : Shape (theta n)) := Subfunctor (CategoryTheory.yoneda.obj t)

/-- The Segal core consists exactly of sections carried by inert globes. -/
def Core (A : Pieces t) : Prop :=
  ∀ (x : Shape (theta n)) (f : x ⟶ t), f ∈ A.obj (op x) ↔
    ∃ (y : Shape (theta n)) (a : x ⟶ y) (b : y ⟶ t),
      globe n y ∧ inert n b ∧ a ≫ b = f

abbrev discrete := CategoryTheory.Functor.const (C := Type) SimplexCategoryᵒᵖ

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

open Theta.Site (SetPre NatMap yo)
open Theta.GlobularTest (Free Parallel Positive)
open Theta.NerveStep (copies)
open Theta (GlobeFaces Support)

abbrev Site4 := theta 4
abbrev D₀ : Site4.Obj := Site4.pt
abbrev D₁ : Site4.Obj := (⟨1,fun _ => (theta 3).pt⟩ : Theta.Shape (theta 3))
abbrev edge : (theta 3).Obj := (⟨1,fun _ => (theta 2).pt⟩ : Theta.Shape (theta 2))
abbrev line (m : ℕ) : Theta.Shape (theta 3) := ⟨m,fun _ => edge⟩
abbrev D₂ : Site4.Obj := line 1
abbrev D₃ : Site4.Obj :=
  (⟨1,fun _ => (⟨1,fun _ => (⟨1,fun _ => (theta 1).pt⟩ : Theta.Shape (theta 1))⟩ :
    Theta.Shape (theta 2))⟩ : Theta.Shape (theta 3))

/-- Read the product of the three columns and its middle factor. -/
def total : Theta.Hom (line 1) (line 3) :=
  ⟨⟨fun i _ => 3*i,fun i h => show 3*i ≤ 3 from Nat.mul_le_mul_left 3 (show i ≤ 1 from h),
    fun _ _ _ _ h => Nat.mul_le_mul_left 3 h⟩,fun _ _ _ => (theta 3).unit edge⟩

def middle : Theta.Hom (line 1) (line 3) :=
  ⟨⟨fun i _ => i+1,fun _ h => Nat.le_trans (Nat.succ_le_succ h) (show 2 ≤ 3 by decide),
    fun _ _ _ _ h => Nat.succ_le_succ h⟩,fun _ _ _ => (theta 3).unit edge⟩

/-- At least one box occurs. If the middle factor of any horizontal
triple is an identity on a path, that path is a vertex. -/
def Wires {O L H : SetPre Site4} (l : NatMap O L) (m : NatMap L H) (p : H.obj D₂) :=
  (¬ ∃ t, m.app t = p) ∧
    ∀ u : H.obj (line 3), H.res (x := D₂) total u = p →
      ∀ t, m.app t = H.res (x := D₂) middle u → ∃ b, l.app b = t

/-- A set-valued nerve as an ordinary Mathlib presheaf. -/
def ordinary (A : SetPre Site4) : (Shape Site4)ᵒᵖ ⥤ Type where
  obj x := A.obj x.unop
  map f := ↾fun a => A.res f.unop a
  map_id x := by apply ConcreteCategory.hom_ext; exact fun a => A.ident a
  map_comp f g := by apply ConcreteCategory.hom_ext; exact fun a => (A.comp g.unop f.unop a).symm

abbrev nerve (A : SetPre Site4) : Full Site4 := ordinary A ⋙ discrete

variable {A B : SetPre Site4} {y z : Site4.Obj} {I : Type} {S : Support Site4}

def onSets (l : NatMap A B) : ordinary A ⟶ ordinary B where
  app x := ↾fun a => l.app (x := x.unop) a
  naturality _ _ f := by apply ConcreteCategory.hom_ext; exact fun a => l.natural f.unop a

abbrev onNerve (l : NatMap A B) : nerve A ⟶ nerve B :=
  Functor.whiskerRight (onSets l) discrete

abbrev Rim (z : Site4.Obj) := Theta.Site.Part (yo (C := Site4) z)

/-- The pointwise indexed sum is a categorical coproduct in simplicial presheaves. -/
def Coproduct (I : Type) (A : SetPre Site4) : Prop :=
  Nonempty (Limits.IsColimit (Limits.Cofan.mk (nerve (copies I A))
    (fun i : I => onNerve (A := A) (B := copies I A) ⟨fun p => ⟨i,p⟩,fun _ _ => rfl⟩)))

/-- Disjoint copies retain the generator index even when faces coincide. -/
def inclusion (I : Type) (P : Rim z) : NatMap (copies I P.asPre) (copies I (yo z)) :=
  ⟨fun q => ⟨q.1,q.2.val⟩,fun _ _ => rfl⟩

def names (t : I → B.obj z) : NatMap (copies I (yo z)) B where
  app q := B.res q.2 (t q.1)
  natural f q := (B.comp f q.2 (t q.1)).symm

def Faces (d : GlobeFaces S y z) (a : I → Bool → A.obj y)
    {P : Rim z} (v : NatMap (copies I P.asPre) A) : Prop :=
  ∀ i e, ∃ h : P.has (d.face e), v.app (x := y) ⟨i,d.face e,h⟩ = a i e

/-- Every pushout of the indicated boundary and labelling maps has the
unique comparison fixed by the lower skeleton and the generating cells.
It is monic and gives a trivial fibration of represented mapping spaces. -/
def Stage (d : GlobeFaces S y z) (a : I → Bool → A.obj y) : Prop :=
  (∃ B, ∃ l : NatMap A B, ∃ t : I → B.obj z, Free d l t a) ∧
  ∃ P : Rim z,
    (∀ {x} (f : Site4.hom x z), P.has f ↔ ¬ active 4 f) ∧
    Coproduct I P.asPre ∧ Coproduct I (yo z) ∧ Mono (onNerve (inclusion I P)) ∧
    (∃! v : NatMap (copies I P.asPre) A, Faces d a v) ∧
    ∀ v : NatMap (copies I P.asPre) A, Faces d a v →
      let b := onNerve (inclusion I P)
      let w := onNerve v
      (∃ (U : Full Site4) (i : nerve (copies I (yo z)) ⟶ U) (j : nerve A ⟶ U),
        IsPushout b w i j) ∧
      ∀ {B} (l : NatMap A B) (t : I → B.obj z), Free d l t a →
        ∀ {U : Full Site4} {i : nerve (copies I (yo z)) ⟶ U} {j : nerve A ⟶ U},
          IsPushout b w i j →
          ∃ f : U ⟶ nerve B, i ≫ f = onNerve (names t) ∧ j ≫ f = onNerve l ∧
            (∀ g : U ⟶ nerve B, i ≫ g = onNerve (names t) → j ≫ g = onNerve l → g = f) ∧
            Mono f ∧ ∀ T : Full Site4, Local T → Extends f T ∧ Geometric f T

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

open Rewriting.Computad (faces₁ faces₂ faces₃)

/-- In the actual support system the boundary is exactly the complement
of active sections. The two face values determine the entire attaching map. -/
private theorem attach (d : GlobeFaces (thetaSystem 4) y z) (a : I → Bool → A.obj y)
    (h : Theta.GlobularTest.Attaches d a) : Stage d a := by
  obtain ⟨B,l,t,u⟩ := h.1
  have p := h.2 l t u
  let P := (thetaSystem 4).proper z
  have eq (v : NatMap (copies I P.asPre) A) :
      Faces d a v ↔ FreeAttachment.HasFaces d a v := by
    constructor
    · intro k i e
      obtain ⟨_,r⟩ := k i e
      exact r
    intro k i e
    exact ⟨((thetaSystem 4).proper_iff _).mpr (d.misses e),k i e⟩
  have uniq := FreeAttachment.unique_faces p u
  have namesWall : Faces d a (FreeAttachment.wall p) := by
    intro i e
    let q := ((thetaSystem 4).proper_iff _).mpr (d.misses e)
    exact ⟨q,FreeAttachment.side p u i e q⟩
  have same (v : NatMap (copies I P.asPre) A) (r : Faces d a v) : v = FreeAttachment.wall p :=
    uniq.unique ((eq v).mp r) ((eq _).mp namesWall)
  refine ⟨h.1,P,fun f => ((thetaSystem 4).proper_iff f).trans
    (not_congr (active_iff 4 f).symm),⟨Repeated.isCoproduct I P.asPre⟩,
    ⟨Repeated.isCoproduct I (yo z)⟩,?_,⟨FreeAttachment.wall p,namesWall,same⟩,?_⟩
  · exact (Sites.mono_iff (FreeAttachment.spanLeft I z)).mpr Theta.NerveStep.rims_mono
  intro v r
  refine ⟨?_,?_⟩
  · exact ⟨_,_,_,IsPushout.of_hasPushout (onNerve (inclusion I P)) (onNerve v)⟩
  intro B' l' t' u' U i j w
  have q := h.2 l' t' u'
  have e : v = FreeAttachment.wall q := by
    apply uniq.unique ((eq v).mp r)
    intro k b
    exact FreeAttachment.side q u' k b (((thetaSystem 4).proper_iff _).mpr (d.misses b))
  subst v
  let f := w.desc (onNerve (names t')) (onNerve l') (FreeAttachment.comm q)
  have l₁ : i ≫ f = onNerve (names t') := w.inl_desc _ _ _
  have l₂ : j ≫ f = onNerve l' := w.inr_desc _ _ _
  have tested : PastingStep.Tested f := FreeAttachment.from_square q w l₁ l₂
  refine ⟨f,l₁,l₂,fun g a b => w.hom_ext (a.trans l₁.symm) (b.trans l₂.symm),tested.mono,?_⟩
  intro T s
  have k := local_of_core s
  exact ⟨fun i m => @Inert.extends_of_pre _ _ _ _ _ (tested.lifting T k) _ _ i m,
    geometric tested k⟩

/-- All globular restrictions, including composites, factor through
globes of dimension at most d. -/
def Within (S : Support Site4) (X : SetPre Site4) {x} (a : X.obj x) (d : ℕ) : Prop :=
  ∀ {g} (f : Site4.hom g x), S.globe g →
    ∃ y, S.globe y ∧ S.size y ≤ d ∧
      ∃ (p : Site4.hom g y) (b : X.obj y), X.res p b = X.res f a

def Skeleton (S : Support Site4) (A B : SetPre Site4)
    (m : ∀ {x}, A.obj x → B.obj x) (d : ℕ) : Prop :=
  ∀ {x} (a : B.obj x), Within S B a d ↔ ∃! b : A.obj x, m b = a

open Theta.TruncationTest

private theorem within_iff {x} (a : B.obj x) (d : ℕ) :
    Within (thetaSystem 4) B a d ↔ (truncation B d).has a := by
  constructor
  · intro h g f v
    exact (Theta.GlobularTest.atMost_iff _ v d).mp (h f v)
  intro h g f v
  exact (Theta.GlobularTest.atMost_iff _ v d).mpr (h f v)

private theorem skeleton_of {m : NatMap A B} {d} (h : Identifies m d) :
    Skeleton (thetaSystem 4) A B m.app d := by
  intro x a
  exact (within_iff a d).trans (h.unique a)

/-- Theorem 1.3 at the three successive stages, allowing arbitrary free
lower models and repeated or equal faces. -/
theorem theorem_1_3 :
    ∃ (S : Support Site4) (d : GlobeFaces S D₀ D₁)
      (e : GlobeFaces S D₁ D₂) (g : GlobeFaces S D₂ D₃),
      S.size D₀ = 0 ∧ S.size D₁ = 1 ∧ S.size D₂ = 2 ∧ S.size D₃ = 3 ∧
      (∀ x, S.globe x ↔ globe 4 x) ∧
      (∀ {x y} (f : Site4.hom x y), (S.active f ↔ active 4 f) ∧ (S.inert f ↔ inert 4 f)) ∧
      ∀ (O E : Type) (a : E → Bool → O),
        Stage (A := Theta.Site.discrete Site4 O) d a ∧
        ∀ {L} {l : NatMap (Theta.Site.discrete Site4 O) L} {t : E → L.obj D₁}, Free d l t a →
          ∀ (I : Type) (b : I → Bool → L.obj D₁), Positive d l b →
            Stage e b ∧
            ∀ {H} {m : NatMap L H} {s : I → H.obj D₂}, Free e m s b →
              ∀ (J : Type) (c : J → Bool → H.obj D₂),
                Parallel e c → (∀ i k, Wires l m (c i k)) →
                Stage g c ∧
                ∀ {T} {k : NatMap H T} {u : J → T.obj D₃}, Free g k u c →
                  Skeleton S (Theta.Site.discrete Site4 O) T (fun a => k.app (m.app (l.app a))) 0 ∧
                  Skeleton S L T (fun a => k.app (m.app a)) 1 ∧
                  Skeleton S H T k.app 2 ∧
                  ∀ {x} (a : T.obj x), Within S T a 3 := by
  refine ⟨thetaSystem 4,faces₁,faces₂,faces₃,rfl,rfl,rfl,rfl,fun x => (globe_iff 4 x).symm,
    fun f => ⟨(active_iff 4 f).symm,(inert_iff 4 f).symm⟩,?_⟩
  let h := Rewriting.IntrinsicTower.tower
  intro O E a
  refine ⟨attach _ _ (h.first O E a),?_⟩
  intro L l t f I b j
  refine ⟨attach _ _ (h.second f I b j),?_⟩
  intro H m s k J c r w
  refine ⟨attach _ _ (h.third f j k J c ⟨r,w⟩),?_⟩
  intro T v u q
  let X : Rewriting.FreeTower := ⟨O,E,I,J,a,L,l,t,f,b,j,H,m,s,k,c,⟨r,w⟩,T,v,u,q⟩
  refine ⟨skeleton_of (identifies X.active₀₃ X.bounds.1),
    skeleton_of (identifies X.active₁₃ X.bounds.2.1),skeleton_of (identifies X.active₃ X.bounds.2.2),?_⟩
  intro x p
  apply (within_iff p 3).mpr
  change (truncation X.T 3).has p
  rw [X.full_three]
  trivial

end
end WeakUnits.Geometry.AttachmentSpace
