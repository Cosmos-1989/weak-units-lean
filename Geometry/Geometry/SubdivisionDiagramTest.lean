module
public import WeakUnits.PartitionTheorems
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.Order.Hom.Basic

@[expose] public section

/-! # The complete restriction diagram and its category of elements -/
namespace WeakUnits.Geometry.Subdivision.DiagramTest
open CategoryTheory
open WeakUnits.Cutting (Ranked RecordsCuts)
open WeakUnits.Join (Levels Listed Across)
open WeakUnits.Theta.Support.Ordinal (Active)
noncomputable section

variable {E : Type} {R : E → E → Prop} {P Q U : E → Prop}
  {A : Ranked R P} {D : Ranked R Q} {K : Ranked R U}

/-- For each retained event the new layer lies in the image of the old
layer. An old layer can have empty image if it has no retained event. -/
structure Piece (A : Ranked R P) (D : Ranked R Q) where
  incl : ∀ x, Q x → P x
  ordinal : Pasting.Arrow A.size D.size
  active : Active ordinal
  places : ∀ y : Subtype Q,
    let t := A.block (Ranked.includeEvent incl y)
    ordinal.atV t.val t.isLt.le ≤ (D.block y).val ∧
      (D.block y).val < ordinal.atV (t.val + 1) t.isLt

def Piece.identity (A : Ranked R P) : Piece A A where
  incl _ := id
  ordinal := Pasting.Arrow.ident _
  active := ⟨rfl,rfl⟩
  places _ := ⟨le_rfl,Nat.lt_succ_self _⟩

def Piece.thenMap (u : Piece A D) (v : Piece D K) : Piece A K where
  incl x hx := u.incl x (v.incl x hx)
  ordinal := u.ordinal.comp v.ordinal
  active := by
    obtain ⟨hu,ku⟩ := u.active
    change u.ordinal.atV 0 _ = 0 at hu
    change u.ordinal.atV A.size _ = D.size at ku
    constructor
    · change v.ordinal.atV (u.ordinal.atV 0 _) _ = 0
      exact (congrArg (fun i : Fin (D.size + 1) => v.ordinal.atV i.val (Nat.le_of_lt_succ i.isLt))
        (show (⟨_,Nat.lt_succ_of_le (u.ordinal.bound _ (Nat.zero_le _))⟩ : Fin (D.size + 1)) =
          ⟨0,Nat.succ_pos _⟩ from Fin.ext hu)).trans v.active.1
    · exact (congrArg (fun i : Fin (D.size + 1) => v.ordinal.atV i.val (Nat.le_of_lt_succ i.isLt))
        (show (⟨_,Nat.lt_succ_of_le (u.ordinal.bound _ (Nat.le_refl _))⟩ : Fin (D.size + 1)) =
          ⟨D.size,Nat.lt_succ_self _⟩ from Fin.ext ku)).trans v.active.2
  places y := by
    have h := u.places (Ranked.includeEvent v.incl y)
    have k := v.places y
    exact ⟨(v.ordinal.mono _ _ _ _ h.1).trans k.1,
      k.2.trans_le (v.ordinal.mono _ _ _ _ h.2)⟩

theorem Piece.counts (u : Piece A D) : A.Counts D u.incl u.ordinal := by
  intro i hi y
  have h := u.places y
  constructor
  · intro k
    exact lt_of_not_ge fun l => (not_le.mpr k) ((u.ordinal.mono _ _ hi _ l).trans h.1)
  · intro l
    exact h.2.trans_le (u.ordinal.mono _ _ _ hi l)

/-- Surjectivity onto blocks makes these maps rigid, even for empty slots. -/
instance : Subsingleton (Piece A D) where
  allEq u v := by
    have hle (s t : Piece A D) (i hi) : s.ordinal.atV i hi ≤ t.ordinal.atV i hi := by
      by_contra! h
      obtain ⟨y,hy⟩ := D.onto ⟨_,h.trans_le (s.ordinal.bound i hi)⟩
      have hs : (D.block y).val < s.ordinal.atV i hi := by rw [hy]; exact h
      have ht := (t.counts i hi y).mpr ((s.counts i hi y).mp hs)
      rw [hy] at ht
      exact Nat.lt_irrefl _ ht
    have e := Pasting.Arrow.ext fun i hi => (hle u v i hi).antisymm (hle v u i hi)
    cases u
    cases v
    dsimp only at e
    cases e
    rfl

variable {B : Type} [SmallCategory B]

/-- Assignment of occurrences to slots of base presentations. -/
structure Regions (B : Type) [SmallCategory B] (E : Type) where
  J : B → Type
  occ : ∀ b, J b → E → Prop
  owner : ∀ {b c : B}, (b ⟶ c) → J c → J b
  unit : ∀ b j, owner (𝟙 b) j = j
  mul : ∀ {b c d : B} (f : b ⟶ c) (g : c ⟶ d) j, owner f (owner g j) = owner (f ≫ g) j
  into : ∀ {b c : B} (f : b ⟶ c) j x, occ c j x → occ b (owner f j) x

variable (S : Regions B E) (R : E → E → Prop)

structure Presentation where
  base : B
  layers : ∀ j, Ranked R (S.occ base j)

variable {S R}

structure Map (p q : Presentation S R) where
  base : p.base ⟶ q.base
  top : ∀ j, Piece (p.layers (S.owner base j)) (q.layers j)

theorem Map.ext {p q : Presentation S R} {f g : Map p q} (h : f.base = g.base) : f = g := by
  cases f
  cases g
  dsimp only at h
  cases h
  congr 1
  exact Subsingleton.elim _ _

def Map.one (p : Presentation S R) : Map p p where
  base := 𝟙 _
  top j := by rw [S.unit]; exact Piece.identity _

def Map.compose {p q r : Presentation S R} (f : Map p q) (g : Map q r) : Map p r where
  base := f.base ≫ g.base
  top j := by rw [← S.mul]; exact (f.top _).thenMap (g.top j)

variable (S R)

instance : SmallCategory (Presentation S R) where
  Hom := Map
  id := Map.one
  comp := Map.compose
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc _ _ _)

def collapse : Presentation S R ⥤ B where
  obj p := p.base
  map f := f.base

/-- The order in a fibre is coordinatewise inclusion of ideal chains. -/
def Flags (b : B) := ∀ j, Levels R (S.occ b j)

instance (b : B) : Preorder (Flags S R b) where
  le u v := ∀ j t, (u j).has t → (v j).has t
  le_refl _ _ _ := id
  le_trans _ _ _ h k j t ht := k j t (h j t ht)

/-- An as yet unspecified system of functors between the fibre categories. -/
structure Restrictions where
  change : ∀ {b c : B}, (b ⟶ c) → Flags S R b →o Flags S R c
  unit : ∀ b x, change (𝟙 b) x = x
  mul : ∀ {b c d : B} (f : b ⟶ c) (g : c ⟶ d) x, change g (change f x) = change (f ≫ g) x

variable {S R}

def Restrictions.transport (T : Restrictions S R) {b c : B} (f : b ⟶ c) :
    Flags S R b ⥤ Flags S R c where
  obj x := T.change f x
  map u := homOfLE ((T.change f).monotone (leOfHom u))

def Restrictions.diagram (T : Restrictions S R) : B ⥤ Cat.{0,0} where
  obj b := Cat.of (Flags S R b)
  map f := (T.transport f).toCatHom
  map_id b := congrArg (fun F : Flags S R b ⥤ Flags S R b => F.toCatHom)
    (CategoryTheory.Functor.ext (F := T.transport (𝟙 b)) (G := 𝟭 _) (T.unit b)
      fun _ _ _ => Subsingleton.elim _ _)
  map_comp {b _ d} f g := congrArg (fun F : Flags S R b ⥤ Flags S R d => F.toCatHom)
    (CategoryTheory.Functor.ext (F := T.transport (f ≫ g))
      (G := T.transport f ⋙ T.transport g) (fun x => (T.mul f g x).symm)
      fun _ _ _ => Subsingleton.elim _ _)

/-- The indices of the restricted blocks embed increasingly into the old
indices with image precisely those blocks meeting the finer slot. -/
def DropsEmpty (A : Ranked R P) (D : Ranked R Q) (k : ∀ x, Q x → P x) : Prop :=
  ∃ s : Fin D.size → Fin A.size,
    (∀ i j, s i < s j ↔ i < j) ∧
    (∀ y, s (D.block y) = A.block (Ranked.includeEvent k y)) ∧
    (∀ i, (∃ j, s j = i) ↔ ∃ x : Subtype P, Q x.val ∧ A.block x = i)

variable (S R)

/-- Compare restrictions along equal ancestor names. -/
theorem restrict_congr {b : B} (x : Flags S R b) {i j : S.J b} (e : i = j)
    (u : ∀ z, P z → S.occ b i z) (v : ∀ z, P z → S.occ b j z) :
    Levels.crop u (x i) = Levels.crop v (x j) := by
  subst i
  rfl

def restrict : Restrictions S R where
  change f :=
    { toFun := fun x j => Levels.crop (S.into f j) (x (S.owner f j))
      monotone' := fun _ _ h j => Levels.mono (S.into f j) (h _) }
  unit b x := by
    funext j
    exact (restrict_congr S R x (S.unit b j) (S.into _ j) (fun _ => id)).trans
      (Levels.unit (x j))
  mul f g x := by
    funext j
    exact (Levels.mul (S.into f (S.owner g j)) (S.into g j) _).trans
      (restrict_congr S R x (S.mul f g j) _ (S.into _ j))

def prefixes (p : Presentation S R) : Flags S R p.base := fun j => (p.layers j).cuts

variable {S R}

theorem Piece.includes (u : Piece A D) (k : ∀ z, Q z → P z) :
    ∀ t, (Levels.crop k A.cuts).has t → D.cuts.has t :=
  ((A.counts_iff D k _).mp u.counts).restrict k

/-- Recover the two endpoint inequalities of the old interval from the
prefixes counted by the active map. -/
theorem lift_piece (k : ∀ z, Q z → P z)
    (w : ∀ t, (Levels.crop k A.cuts).has t → D.cuts.has t) : Nonempty (Piece A D) := by
  obtain ⟨u,hu,ht,_⟩ := (Cutting.Scale.ordinal A.scale D.scale k).mp w
  have e := (A.counts_iff D k u).mpr ht
  refine ⟨⟨k,u,hu,?_⟩⟩
  intro y
  let t := A.block (Ranked.includeEvent k y)
  exact ⟨le_of_not_gt fun hy => (Nat.lt_irrefl t.val) ((e _ t.isLt.le y).mp hy),
    (e _ t.isLt y).mpr (Nat.lt_succ_self _)⟩

variable (S R)

theorem forward {p q : Presentation S R} (f : p ⟶ q) :
    (restrict S R).change f.base (prefixes S R p) ≤ prefixes S R q :=
  fun j => (f.top j).includes (S.into f.base j)

theorem lift {p q : Presentation S R} (f : p.base ⟶ q.base) :
    (∃! g : p ⟶ q, (collapse S R).map g = f) ↔
      (restrict S R).change f (prefixes S R p) ≤ prefixes S R q := by
  constructor
  · rintro ⟨g,rfl,_⟩
    exact forward S R g
  intro w
  exact ⟨⟨f,fun j => Classical.choice (lift_piece (S.into f j) (w j))⟩,rfl,
    fun _ h => Map.ext h⟩

abbrev Total := Grothendieck (restrict S R).diagram

theorem total_ext {x y : Total S R} (f g : x ⟶ y) (h : f.base = g.base) : f = g := by
  refine Grothendieck.ext f g h ?_
  exact Subsingleton.elim (α := (show Flags S R y.base from
    (((restrict S R).diagram.map g.base).toFunctor.obj x.fiber)) ⟶
    (show Flags S R y.base from y.fiber)) _ _

def assemble : Presentation S R ⥤ Total S R where
  obj p := ⟨p.base,prefixes S R p⟩
  map {_ q} f := ⟨f.base,@homOfLE (Flags S R q.base) _ _ _ (forward S R f)⟩
  map_id _ := total_ext S R _ _ rfl
  map_comp _ _ := total_ext S R _ _ rfl

def unpack (h : Listed E) (x : Total S R) : Presentation S R :=
  ⟨x.base, fun j => Ranked.ofCuts h ((show Flags S R x.base from x.fiber) j)⟩

theorem assemble_iso (h : Listed E) : (assemble S R).IsIso where
  faithful := ⟨fun {p q f g} e => Map.ext
    (congrArg (fun a : (assemble S R).obj p ⟶ (assemble S R).obj q => a.base) e)⟩
  full := by
    constructor
    intro p q f
    have w := @leOfHom (Flags S R q.base) _ _ _ f.fiber
    obtain ⟨g,hg,_⟩ := (lift S R (p := p) (q := q) f.base).mpr w
    exact ⟨g,total_ext S R _ _ hg⟩
  bijective_obj := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨unpack S R h,?_,?_⟩
    · rintro ⟨b,p⟩
      exact congrArg (Presentation.mk b) (funext fun j => Ranked.of_cuts h (p j))
    rintro ⟨b,x⟩
    exact congrArg (Grothendieck.mk b)
      (funext fun j => Ranked.cuts_of h ((show Flags S R b from x) j))

/-- All restriction functors are specified on every chain. They remove
empty blocks, and the isomorphism takes a presentation to its interior
prefixes. For each base arrow the last clause tests unique lifting. -/
theorem subdivision_diagram (h : Listed E) :
    ∃ T : Restrictions S R,
      (∀ {b c : B} (f : b ⟶ c) (x : Flags S R b) j t,
        (T.change f x j).has t ↔
          Across (S.occ c j) t ∧ ∃ s, (x (S.owner f j)).has s ∧
            ∀ z, t z = true ↔ S.occ c j z ∧ s z = true) ∧
      ∃ read : ∀ p : Presentation S R, Flags S R p.base,
        (∀ p j, RecordsCuts (p.layers j) (read p j)) ∧
        (∀ (p : Presentation S R) {c : B} (f : p.base ⟶ c) j,
          ∃ D : Ranked R (S.occ c j),
            RecordsCuts D (T.change f (read p) j) ∧
            DropsEmpty (p.layers (S.owner f j)) D (S.into f j)) ∧
        ∃ e : IsoCat (Presentation S R) (Grothendieck T.diagram),
          e.functor ⋙ Grothendieck.forget T.diagram = collapse S R ∧
          (∀ p, e.functor.obj p = ⟨p.base,read p⟩) ∧
          ∀ (p q : Presentation S R) (f : p.base ⟶ q.base),
            (∃! g : p ⟶ q, (collapse S R).map g = f) ↔
              ∀ j t, (T.change f (read p) j).has t → (read q j).has t := by
  let := assemble_iso S R h
  refine ⟨restrict S R,?_,prefixes S R,fun _ _ => (Cutting.records_iff _ _).mpr rfl,?_,
    (assemble S R).asIsomorphism,rfl,fun _ => rfl,fun _ _ f => lift S R f⟩
  · intro b c f x j t
    constructor
    · rintro ⟨a,s,hs,rfl⟩
      exact ⟨a,s,hs,fun _ => Levels.mark⟩
    rintro ⟨a,s,hs,k⟩
    exact ⟨a,s,hs,funext fun z => Bool.eq_iff_iff.mpr (Levels.mark.trans (k z).symm)⟩
  intro p c f j
  let A := p.layers (S.owner f j)
  let k := S.into f j
  exact ⟨A.restrict h k,(Cutting.records_iff _ _).mpr (A.restrict_cuts h k).symm,
    A.surviving h k,A.order_surviving h k,A.surviving_at h k,A.survives h k⟩

end
end WeakUnits.Geometry.Subdivision.DiagramTest
