module
public import WeakUnits.TamsamaniProducts

@[expose] public section

/-!
# The one-dimensional Segal comparison

The hypothesis on X says that the map from each strict tuple fibre to
the product of its individual edge fibres induces a bijection on components.
For fibrant Segal spaces this is the component part of the Segal
equivalence over a fixed tuple. The conclusion is a bijection from D₁X
in degree m to the disjoint union of strings of m composable arrows.
All consecutive edge operators agree with the displayed coordinates.
-/

namespace WeakUnits.Tamsamani.One
open WeakUnits.Components
universe u

variable {m r : Nat} {X : Space.{u} 1}

/-- The ith spine edge of [m]. -/
def step (i : Fin m) : Delta 1 m := Delta.edge i.castSucc i.succ (Nat.le_succ i.val)

/-- The m-simplices of the discrete construction D, evaluated vertically at 0. -/
abbrev Cells (X : Space 1) (m : Nat) := Pc (H X) (cons m (zero 0))
abbrev Fibre (a : Tuple X m) := Pc (fibre X a) (zero 0)
abbrev Edges (a : Tuple X m) (i : Fin m) := fibre X (a ∘ (step i).app)

/-- The Segal operator on strict tuple fibres, before applying components. -/
def segal (a : Tuple X m) : Hom (fibre X a) (product (Edges a)) where
  app x i := (fibreMap X a (step i)).app x
  nat b s x := funext fun i => (fibreMap X a (step i)).nat b s x

/-- The input is tested on X and the strict products of its edge fibres. -/
def Input (X : Space 1) : Prop :=
  ∀ m (a : Tuple X m), Function.Injective (pcMap (segal a) (zero 0)) ∧
    Function.Surjective (pcMap (segal a) (zero 0))

def put (a : Tuple X m) : Fibre a → Cells X m :=
  packDAt a (zero 0) ∘ pcMap (lift (zero_good _) (Hom.id (fibre X a))) (zero 0)

def read (X : Space 1) (m : Nat) (x : Cells X m) : Σ a : Tuple X m, Fibre a :=
  let z := unpackD X m (zero 0) x
  ⟨z.1,pcMap (inclusion (fibre X z.1)) (zero 0) z.2⟩

theorem read_put (a : Tuple X m) (x : Fibre a) : read X m (put a x) = ⟨a,x⟩ := by
  let z := pcMap (lift (zero_good _) (Hom.id (fibre X a))) (zero 0) x
  have eq : unpackD X m (zero 0) (put a x) = ⟨a,z⟩ :=
    (D_coproduct X m (zero 0)).2 ⟨a,z⟩
  unfold read
  rw [eq]
  induction x using Quotient.inductionOn with | _ => rfl

theorem put_read (X : Space 1) (m : Nat) (x : Cells X m) :
    put (read X m x).1 (read X m x).2 = x := by
  have cover : ∃ z, packD X m (zero 0) z = x :=
    ⟨unpackD X m (zero 0) x,(D_coproduct X m (zero 0)).1 x⟩
  obtain ⟨⟨a,z⟩,rfl⟩ := cover
  unfold read
  rw [(D_coproduct X m (zero 0)).2 ⟨a,z⟩]
  induction z using Quotient.inductionOn with | _ => rfl

/-- Every outer simplicial operator is the induced map on the corresponding
strict fibres. This includes identities and arbitrary degeneracies. -/
theorem put_res (a : Tuple X m) (x : Fibre a) (d : Delta r m) :
    pcRes (H X) (join d (Op.ident (zero 0))) (put a x) =
      put (a ∘ d.app) (pcMap (fibreMap X a d) (zero 0) x) := by
  induction x using Quotient.inductionOn with | _ => rfl

/-- In degree zero the tuple alone determines the cell. -/
theorem unique_zero (a : Tuple X 0) : ∃ c : Fibre a, ∀ d, d = c := by
  obtain ⟨x,hx⟩ := fibre_zero X a (zero 0) 0
  refine ⟨cls _ x,?_⟩
  intro d
  induction d using Quotient.inductionOn with
  | _ t => exact congrArg (cls _) (hx t)

def edgeClasses (a : Tuple X m) (x : Fibre a) (i : Fin m) : Fibre (X := X) (a ∘ (step i).app) :=
  pcMap (fibreMap X a (step i)) (zero 0) x

/-- Dropping H in dimension zero is a bijection. -/
theorem base (A : Space 0) :
    Function.Injective (pcMap (inclusion A) (zero 0)) ∧
    Function.Surjective (pcMap (inclusion A) (zero 0)) := by
  let g := pcMap (lift (zero_good _) (Hom.id A)) (zero 0)
  have l : Function.LeftInverse g (pcMap (inclusion A) (zero 0)) := by
    intro z
    induction z using Quotient.inductionOn with | _ => rfl
  refine ⟨l.injective,fun z => ⟨g z,?_⟩⟩
  induction z using Quotient.inductionOn with | _ => rfl

theorem tuple_edges (a : Tuple X m) (h : Input X) :
    Function.Injective (edgeClasses a) ∧ Function.Surjective (edgeClasses a) := by
  let A := Edges a
  let prepare := pcMap (lift (zero_good _) (Hom.id (product A))) (zero 0)
  let compare := (tupleD A).app (p := zero 0) (k := 0)
  let forget := fun i => pcMap (inclusion (A i)) (zero 0)
  have prod := D_products A (List.finRange m) (by simp) (zero 0) 0
  have eq (z : Fibre a) (i : Fin m) :
      edgeClasses a z i = forget i (compare (prepare (pcMap (segal a) (zero 0) z)) i) := by
    induction z using Quotient.inductionOn with | _ => rfl
  have inverse (z : Pc (product A) (zero 0)) :
      pcMap (inclusion (product A)) (zero 0) (prepare z) = z := by
    induction z using Quotient.inductionOn with | _ => rfl
  constructor
  · intro x y e
    apply (h m a).1
    rw [← inverse (pcMap (segal a) _ x),← inverse (pcMap (segal a) _ y)]
    apply congrArg
    apply prod.1
    funext i
    apply (base (A i)).1
    exact (eq x i).symm.trans ((congrFun e i).trans (eq y i))
  · intro y
    obtain ⟨w,hw⟩ := Classical.skolem.mp (fun i => (base (A i)).2 (y i))
    obtain ⟨z,hz⟩ := prod.2 w
    obtain ⟨x,hx⟩ := (h m a).2 (pcMap (inclusion (product A)) (zero 0) z)
    have e : prepare (pcMap (segal a) (zero 0) x) = z :=
      (base _).1 ((inverse _).trans hx)
    refine ⟨x,funext fun i => (eq x i).trans ?_⟩
    exact (congrArg (forget i) (congrFun ((congrArg compare e).trans hz) i)).trans (hw i)

abbrev Strings (X : Space 1) (m : Nat) :=
  Σ a : Tuple X m, ∀ i : Fin m, Fibre (X := X) (a ∘ (step i).app)

def spine (X : Space 1) (m : Nat) (x : Cells X m) : Strings X m :=
  ⟨(read X m x).1,edgeClasses _ (read X m x).2⟩

theorem spine_bijective (h : Input X) (m : Nat) :
    Function.Injective (spine X m) ∧ Function.Surjective (spine X m) := by
  constructor
  · intro x y e
    suffices read X m x = read X m y by
      rw [← put_read X m x,← put_read X m y,this]
    unfold spine at e
    generalize read X m x = u at e ⊢
    generalize read X m y = v at e ⊢
    obtain ⟨a,b⟩ := u
    obtain ⟨c,d⟩ := v
    have tag : a = c := (Sigma.mk.inj e).1
    subst c
    exact congrArg (Sigma.mk a) ((tuple_edges a h).1 (eq_of_heq (Sigma.mk.inj e).2))
  · rintro ⟨a,t⟩
    obtain ⟨z,rfl⟩ := (tuple_edges a h).2 t
    refine ⟨put a z,?_⟩
    unfold spine
    rw [read_put]

theorem spine_step (x : Cells X m) (i : Fin m) :
    pcRes (H X) (join (step i) (Op.ident (zero 0))) x =
      put ((spine X m x).1 ∘ (step i).app) ((spine X m x).2 i) := by
  have e := put_res (read X m x).1 (read X m x).2 (step i)
  rw [put_read] at e
  exact e


/-- The actual horizontal restriction on D₁X. -/
def res (d : Delta r m) (x : Cells X m) : Cells X r :=
  pcRes (H X) (join d (Op.ident (zero 0))) x

def obj (X : Space 1) (x : Cells X 0) := (read X 0 x).1 0

theorem objects (X : Space 1) :
    Function.Injective (obj X) ∧ Function.Surjective (obj X) := by
  constructor
  · intro x y h
    have eq : (read X 0 x).1 = (read X 0 y).1 := by
      funext i
      rw [show i = 0 by omega]
      exact h
    suffices read X 0 x = read X 0 y by
      rw [← put_read X 0 x,← put_read X 0 y,this]
    generalize read X 0 x = u at eq ⊢
    generalize read X 0 y = v at eq ⊢
    obtain ⟨a,c⟩ := u
    obtain ⟨b,d⟩ := v
    change a = b at eq
    subst b
    obtain ⟨w,hw⟩ := unique_zero a
    rw [hw c,hw d]
  · intro x
    let a : Tuple X 0 := fun _ => x
    obtain ⟨z,_⟩ := unique_zero a
    refine ⟨put a z,?_⟩
    unfold obj
    rw [read_put]

def vertices (x : Cells X m) : Tuple X m := fun i => obj X (res (Delta.point i) x)

theorem read_res (x : Cells X m) (d : Delta r m) :
    (read X r (res d x)).1 = (read X m x).1 ∘ d.app := by
  have e := put_res (read X m x).1 (read X m x).2 d
  rw [put_read] at e
  unfold res
  rw [e,read_put]

theorem vertices_read (x : Cells X m) : vertices x = (read X m x).1 := by
  funext i
  unfold vertices obj
  rw [read_res]
  rfl

theorem over_tuple (a : Tuple X m) (x : Cells X m) (h : vertices x = a) :
    ∃ z : Fibre a, put a z = x := by
  rw [vertices_read] at h
  subst a
  exact ⟨_,put_read X m x⟩

theorem put_inj (a : Tuple X m) : Function.Injective (put a) := by
  intro b c e
  have h := congrArg (read X m) e
  rw [read_put,read_put] at h
  exact eq_of_heq (Sigma.mk.inj h).2

/-- Strict Segal property on D₁X. Each compatible tuple of actual
1-simplices extends uniquely. Compatibility and realization are tested
using the actual vertex and edge operators of the simplicial set. -/
theorem strict_segal (h : Input X) (a : Tuple X m) (y : Fin m → Cells X 1)
    (matching : ∀ i, vertices (y i) = a ∘ (step i).app) :
    ∃ x : Cells X m, vertices x = a ∧ (∀ i, res (step i) x = y i) ∧
      ∀ z : Cells X m, vertices z = a → (∀ i, res (step i) z = y i) → z = x := by
  obtain ⟨t,ht⟩ := Classical.skolem.mp (fun i => over_tuple _ (y i) (matching i))
  obtain ⟨z,hz⟩ := (tuple_edges a h).2 t
  have ev (i : Fin m) : res (step i) (put a z) = y i :=
    (put_res a z (step i)).trans ((congrArg (put _) (congrFun hz i)).trans (ht i))
  refine ⟨put a z,?_,ev,?_⟩
  · rw [vertices_read,read_put]
  · intro w hw ew
    obtain ⟨v,rfl⟩ := over_tuple a w hw
    apply congrArg (put a)
    apply (tuple_edges a h).1
    funext i
    exact put_inj _ ((put_res a v (step i)).symm.trans
      ((ew i).trans ((ev i).symm.trans (put_res a z (step i)))))

end WeakUnits.Tamsamani.One
