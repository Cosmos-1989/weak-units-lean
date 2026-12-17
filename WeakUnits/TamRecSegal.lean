module
public import WeakUnits.TamRec

@[expose] public section

/-!
# Segal maps with all tuples at once

The codomain of the Segal map is the disjoint union, over strings of
objects, of the products of the hom fibres. The decomposition is natural
at every inner operator. We prove recursive coverage of the entire map,
including the strict fibres above tuples which mix distinct summands.
-/
namespace WeakUnits.Tamsamani.Recursive
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {X Y : Space.{u} n}
    {U V : Space.{u} (n+1)} {I : Type v}

/-- A coproduct of maps between two presentations with the same index set. -/
theorem sum_coverage {Z W : I → Space.{u} n}
    (S : Split Z X) (T : Split W Y)
    (f : ∀ i, Hom (Z i) (W i)) (hf : ∀ i, DiscreteCoverage (f i))
    (g : Hom X Y)
    (sq : ∀ i {p k} (x : (Z i).pt p k), g.app ((S.inj i).app x) =
      (T.inj i).app ((f i).app x)) :
    DiscreteCoverage g := by
  cases n with
  | zero =>
    intro p k
    constructor
    · intro x y e
      obtain ⟨i,x,rfl⟩ := S.cover x
      obtain ⟨j,y,rfl⟩ := S.cover y
      rw [sq,sq] at e
      cases T.separate _ _ e
      exact congrArg (S.inj i).app ((hf i p k).1 (T.mono _ _ _ e))
    · intro y
      obtain ⟨i,y,rfl⟩ := T.cover y
      obtain ⟨x,rfl⟩ := (hf i p k).2 y
      exact ⟨_,sq i x⟩
  | succ n =>
    constructor
    · intro y
      obtain ⟨i,y,rfl⟩ := T.cover y
      obtain ⟨x,rfl⟩ := (hf i).1 y
      exact ⟨_,sq i x⟩
    · intro m a
      let b : Tuple Y m := fun j => g.app (a j)
      by_cases e : ∃ p k, Nonempty ((fibre Y b).pt p k)
      · obtain ⟨p,k,⟨z⟩⟩ := e
        obtain ⟨i,d,hd⟩ := T.single b z
        have find (t : Fin (m+1)) : ∃ x, (S.inj i).app x = a t := by
          obtain ⟨j,x,hx⟩ := S.cover (a t)
          have h : (T.inj j).app ((f j).app x) = (T.inj i).app (d t) :=
            (sq j x).symm.trans ((congrArg g.app hx).trans (congrFun hd t).symm)
          cases T.separate _ _ h
          exact ⟨x,hx⟩
        obtain ⟨c,hc⟩ := Classical.skolem.mp find
        have e : (fun j => (S.inj i).app (c j)) = a := funext hc
        subst a
        let v : Tuple (W i) m := fun t => (f i).app (c t)
        have eq : (fun t => g.app ((S.inj i).app (c t))) =
            (fun t => (T.inj i).app (v t)) := funext fun t => sq _ _
        have changeTarget : ∃ r : Hom (fibre (W i) v)
            (fibre Y (fun t => g.app ((S.inj i).app (c t)))), Iso r ∧
            ∀ {p k} (x : (fibre (W i) v).pt p k),
              (r.app x).val = (T.inj i).app x.val := by
          rw [eq]
          exact ⟨_,T.iso_fibre i v,fun _ => rfl⟩
        obtain ⟨r,hr,er⟩ := changeTarget
        apply across ((hf i).2 m c) _ (fibreNat (S.inj i) c) r (S.iso_fibre _ _) hr
        intro p k x
        exact Subtype.ext ((sq i x.val).trans (er ((fibreNat (f i) c).app x)).symm)
      · exact empty_target _ (fun y => e ⟨_,_,⟨y⟩⟩)

/-- Coproduct computed pointwise, with the inner operators fixing the label. -/
def sum {J : Type u} (A : J → Space.{u} n) : Space n where
  pt p k := Σ i, (A i).pt p k
  res b s x := ⟨x.1,(A x.1).res b s x.2⟩
  ident x := congrArg (Sigma.mk x.1) ((A x.1).ident x.2)
  comp b c s t x := congrArg (Sigma.mk x.1) ((A x.1).comp b c s t x.2)

def sumSplit {J : Type u} (A : J → Space.{u} n) : Split A (sum A) where
  inj i := ⟨fun x => ⟨i,x⟩,fun _ _ _ => rfl⟩
  mono _ _ _ := fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
  cover x := ⟨x.1,x.2,rfl⟩
  separate _ _ e := congrArg Sigma.fst e

/-- The strings of m composable homs, with object tuples retained. -/
def strings (U : Space (n+1)) (m : Nat) :=
  sum (fun a : Tuple U m => product (edgeFibre a))

def splitLayer (g : Globular U) (m : Nat) :
    Split (fun a : Tuple U m => fibre U a) (layer U m) where
  inj _ := ⟨fun x => x.val,fun _ _ _ => rfl⟩
  mono _ _ _ := fun _ _ => Subtype.ext
  cover x := ⟨tuple U x,⟨_,over_of_good (g x)⟩,rfl⟩
  separate := by
    intro i j p k x y h
    exact (Over.unique x.property).symm.trans
      ((congrArg (tuple U) h).trans (Over.unique y.property))

/-- Restrict to all edges, simultaneously over all tuples of objects. -/
def segal (g : Globular U) (m : Nat) : Hom (layer U m) (strings U m) where
  app x := ⟨tuple U x,(segalMap (tuple U x)).app ⟨x,over_of_good (g x)⟩⟩
  nat := by
    intro p q k l b s x
    have e : Over U (tuple U x) ((layer U m).res b s x) :=
      (over_of_good (g x)).res b s
    have aux (a : Tuple U m) (h : Over U a ((layer U m).res b s x)) :
        (⟨a,(segalMap a).app ⟨_,h⟩⟩ : (strings U m).pt p k) =
        ⟨tuple U ((layer U m).res b s x),
          (segalMap _).app ⟨_,over_of_good (g _)⟩⟩ := by
      cases Over.unique h
      rfl
    exact (aux _ e).symm.trans
      (congrArg (Sigma.mk (tuple U x))
        ((segalMap (tuple U x)).nat b s ⟨x,over_of_good (g x)⟩))

theorem segal_sum (g : Globular U) (m : Nat)
    (h : ∀ a : Tuple U m, DiscreteCoverage (segalMap a)) :
    DiscreteCoverage (segal g m) := by
  apply sum_coverage (splitLayer g m) (sumSplit _) segalMap h
  intro a p k y
  obtain ⟨x,hx⟩ := y
  cases Over.unique hx
  rfl

theorem strong_globular {X : Space n} (h : Strong X) : Globular X := by
  cases n with
  | zero => exact zero_good _
  | succ => exact h.1

/-- Coverage on objects, recursively on hom spaces, and bijectivity
at depth zero. Essential surjectivity holds with equality at every depth. -/
def OnHoms : {n : Nat} → {X Y : Space.{u} n} → Hom X Y → Prop
  | 0, _, _, f => Function.Injective (f.app (p := zero 0) (k := 0)) ∧
      Function.Surjective (f.app (p := zero 0) (k := 0))
  | n+1, X, _, f => Function.Surjective (f.app (p := zero (n+1)) (k := 0)) ∧
      ∀ a : Tuple X 1, OnHoms (n := n) (fibreNat f a)

theorem onHoms {f : Hom X Y} (h : DiscreteCoverage f) : OnHoms f := by
  induction n with
  | zero => exact h _ _
  | succ n ih => exact ⟨h.1,fun a => ih (h.2 1 a)⟩

/-- A sufficient form of the Tamsamani conditions. The zero layer
is strictly discrete via its degeneracy from the object set. Every
Segal map is tested at once on the full space of strings. -/
def RecursiveObject : {n : Nat} → Space.{u} n → Prop
  | 0, X => IsSet X
  | n+1, X => ∃ g : Globular X,
      (∀ p k, Function.Injective (constantAt X p k) ∧ Function.Surjective (constantAt X p k)) ∧
      (∀ m, RecursiveObject (n := n) (layer X m)) ∧ (∀ m, OnHoms (segal g m))

theorem recursive_of_strong (h : Strong X) : RecursiveObject X := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ⟨h.1,outer_discrete h.1,fun m => ih (h.2.1 m),
      fun m => onHoms (segal_sum h.1 m (h.2.2 m))⟩

/-- The recursive Segal construction in all dimensions under explicit
spine lifting on the iterated strict tuple fibres. -/
theorem recursive_D (X : Space n) (h : SpineLifts X) : RecursiveObject (D X) :=
  recursive_of_strong (strong_D X h)

end WeakUnits.Tamsamani.Recursive
