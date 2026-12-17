module
public import WeakUnits.TamRecSegal

@[expose] public section

/-!
# Detecting recursive comparisons by D

The comparison tests surjectivity on objects above every source tuple,
and bijectivity on components at the bottom. We prove that D preserves
and reflects this test and detects its object analogue. No completion
is used. In particular this test at positive depth is stronger than
essential surjectivity on the ordinary truncation.
-/
namespace WeakUnits.Tamsamani.Recursive
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {X Y A B : Space.{u} n} {f : Hom X Y}
    {U V : Space.{u} (n+1)} {I : Type v}

noncomputable def inverse (h : Iso f) : Hom Y X where
  app := fun {p k} y => Classical.choose ((h p k).2 y)
  nat := by
    intro p q k l b s y
    apply (h p k).1
    rw [Classical.choose_spec ((h p k).2 _),f.nat,Classical.choose_spec ((h q l).2 _)]

theorem back (h : Iso f) (y : Y.pt p k) : f.app ((inverse h).app y) = y :=
  Classical.choose_spec ((h _ _).2 y)

theorem forth (h : Iso f) (x : X.pt p k) : (inverse h).app (f.app x) = x :=
  (h p k).1 (back h _)

theorem iso_inverse (h : Iso f) : Iso (inverse h) :=
  fun _ _ => ⟨Function.LeftInverse.injective (back h),fun x => ⟨_,forth h x⟩⟩

theorem across_iff (g : Hom A B)
    (l : Hom X A) (r : Hom Y B) (hl : Iso l) (hr : Iso r)
    (sq : ∀ {p k} (x : X.pt p k), g.app (l.app x) = r.app (f.app x)) :
    DiscreteCoverage f ↔ DiscreteCoverage g := by
  refine ⟨fun h => across h g l r hl hr sq,fun h => ?_⟩
  apply across h f _ _ (iso_inverse hl) (iso_inverse hr)
  intro p k x
  apply (hr _ _).1
  rw [back,← sq,back]

/-- The componentwise comparison of elementary functions in a square. -/
theorem bij_square {M N P Q : Type u} {a : M → N} {b : P → Q}
    {l : M → P} {r : N → Q} (hl : Function.Injective l ∧ Function.Surjective l)
    (hr : Function.Injective r ∧ Function.Surjective r)
    (sq : ∀ z, b (l z) = r (a z)) :
    (Function.Injective a ∧ Function.Surjective a) ↔
    (Function.Injective b ∧ Function.Surjective b) := by
  refine ⟨fun h => across_square hl hr h sq,fun h => ⟨?_,?_⟩⟩
  · intro x y e
    apply hl.1
    apply h.1
    rw [sq,sq,e]
  · intro y
    obtain ⟨z,hz⟩ := h.2 (r y)
    obtain ⟨x,rfl⟩ := hl.2 z
    exact ⟨x,hr.1 ((sq x).symm.trans hz)⟩

theorem detect_map (f : Hom X Y) : Covers f ↔ DiscreteCoverage (mapD f) := by
  induction n with
  | zero =>
    have h (p : Shape 0) : (Function.Injective (pcMap (mapH f) p) ∧
        Function.Surjective (pcMap (mapH f) p)) ↔
        (Function.Injective (pcMap f p) ∧ Function.Surjective (pcMap f p)) := by
      apply bij_square (zero_comparison X p) (zero_comparison Y p)
      intro x
      induction x using Quotient.inductionOn with | _ => rfl
    constructor
    · intro hf p k
      cases p
      exact (h _).mpr hf
    · intro hf
      exact (h _).mp (hf _ 0)
  | succ n ih =>
    have comp (m : Nat) (a : Tuple X m) : Covers (fibreNat f a) ↔
        DiscreteCoverage (fibreNat (mapD f) (dtuple a)) := by
      rw [ih]
      apply across_iff _ _ _ (iso_toFibre a) (iso_toFibre (U := Y) (m := m) (fun i => f.app (a i)))
      intro p k x
      induction x using Quotient.inductionOn with | _ => rfl
    constructor
    · intro hf
      constructor
      · intro y
        obtain ⟨y,rfl⟩ := (object_bijective Y).2 y
        obtain ⟨x,rfl⟩ := hf.1 y
        exact ⟨dobj X x,rfl⟩
      · intro m b
        obtain ⟨a,ha⟩ := Classical.skolem.mp (fun i => (object_bijective X).2 (b i))
        have e : dtuple (U := X) (m := m) a = b := funext ha
        subst b
        exact (comp m _).mp (hf.2 m a)
    · intro hf
      refine ⟨?_,fun m a => (comp m a).mpr (hf.2 m _)⟩
      intro y
      obtain ⟨z,hz⟩ := hf.1 (dobj Y y)
      obtain ⟨x,rfl⟩ := (object_bijective X).2 z
      exact ⟨x,(object_bijective Y).1 hz⟩

theorem strong_summand {Z : I → Space.{u} n} (S : Split Z X) (h : Strong X) (i : I) :
    Strong (Z i) := by
  induction n with
  | zero =>
    intro p k l x s t
    apply S.mono i p l
    unfold vertical
    rw [(S.inj i).nat,(S.inj i).nat]
    exact h _ _ _
  | succ n ih =>
    refine ⟨?_,fun m => ih (S.layerSplit m) (h.2.1 m),?_⟩
    · intro p k x q l b c e s t
      apply S.mono i q l
      rw [(S.inj i).nat,(S.inj i).nat]
      exact h.1 _ _ _ e _ _
    · intro m a
      refine (across_iff _ (fibreNat (S.inj i) a) (onEdges (S.inj i) a)
        (S.iso_fibre i a) ?_ (edge_square (S.inj i) a)).mpr (h.2.2 m _)
      exact product_iso (fun j => fibreNat (S.inj i) (a ∘ (spineEdge j).app))
        (fun j => S.iso_fibre i _)

/-- Recursive tests on the Segal maps at every prescribed tuple. -/
def TupleSegal : {n : Nat} → Space.{u} n → Prop
  | 0, _ => True
  | n+1, X => ∀ m (a : Tuple X m), Covers (segalMap a) ∧
      TupleSegal (n := n) (fibre X a)

theorem of_lifts (h : SpineLifts X) : TupleSegal X := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact fun m a => ⟨recursive_coverage (h m a).1,ih (h m a).2⟩

/-- The discrete output has all the strict recursive tests precisely
when the input passes the component tests on the iterated tuples. -/
theorem detect_object (X : Space n) : TupleSegal X ↔ Strong (D X) := by
  induction n with
  | zero => exact ⟨fun _ => fun _ _ _ => rfl,fun _ => trivial⟩
  | succ n ih =>
    have comp (m : Nat) (a : Tuple X m) : Covers (segalMap a) ↔
        DiscreteCoverage (segalMap (dtuple a)) := by
      rw [detect_map]
      apply across_iff _ _ _ (iso_toFibre a) (iso_compareEdges a)
      intro p k x
      induction x using Quotient.inductionOn with | _ => rfl
    constructor
    · intro h
      refine ⟨globular_D X,fun m => strong_sum (splitD X m)
        (fun a => (ih _).mp (h m a).2),?_⟩
      intro m b
      obtain ⟨a,ha⟩ := Classical.skolem.mp (fun i => (object_bijective X).2 (b i))
      have e : dtuple (U := X) (m := m) a = b := funext ha
      subst b
      exact (comp m a).mp (h m a).1
    · intro h m a
      exact ⟨(comp m a).mpr (h.2.2 m _),
        (ih _).mpr (strong_summand (splitD X m) (h.2.1 m) a)⟩

end WeakUnits.Tamsamani.Recursive
