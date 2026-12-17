module
public import WeakUnits.TamsamaniTransfer

@[expose] public section

/-!
# Recursive Segal tests after taking components

We use surjectivity on actual objects at each positive depth, and test
all tuple fibres, rather than just the binary hom fibres. At depth zero
the test is a bijection. The discrete outputs produced by D satisfy this
strong form of the Segal tests when the input tuple restrictions have
the lifting property. This file checks closure under arbitrary disjoint
unions, including tuples with entries in several distinct summands.
-/
namespace WeakUnits.Tamsamani.Recursive
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {X Y A B : Space.{u} n}
    {U V : Space.{u} (n+1)} {I : Type v}

theorem iso_id (X : Space n) : Iso (Hom.id X) :=
  fun _ _ => ⟨fun _ _ h => h,fun y => ⟨y,rfl⟩⟩

theorem iso_coverage {f : Hom X Y} (h : Iso f) : DiscreteCoverage f := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ⟨(h _ _).2,fun _ a => ih (iso_fibreNat h a)⟩

/-- A square with isomorphisms as its sides transports a recursive test. -/
theorem across {f : Hom X Y} (hf : DiscreteCoverage f) (g : Hom A B)
    (l : Hom X A) (r : Hom Y B) (hl : Iso l) (hr : Iso r)
    (sq : ∀ {p k} (x : X.pt p k), g.app (l.app x) = r.app (f.app x)) :
    DiscreteCoverage g := by
  induction n with
  | zero => exact fun p k => across_square (hl p k) (hr p k) (hf p k) (fun z => sq z)
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨t,rfl⟩ := (hr _ _).2 y
      obtain ⟨s,rfl⟩ := hf.1 t
      exact ⟨l.app s,sq _⟩
    · intro m a
      obtain ⟨c,hc⟩ := Classical.skolem.mp (fun i => (hl (cons 0 (zero n)) 0).2 (a i))
      have ae : (fun i => l.app (p := cons 0 (zero n)) (k := 0) (c i)) = a := funext hc
      subst a
      let d : Tuple Y m := fun i => f.app (c i)
      have eq : (fun i => g.app (l.app (c i))) = (fun i => r.app (d i)) :=
        funext fun i => sq (c i)
      have changeTarget : ∃ t : Hom (fibre Y d)
          (fibre B (fun i => g.app (l.app (c i)))), Iso t ∧
          ∀ {p k} (x : (fibre Y d).pt p k), (t.app x).val = r.app x.val := by
        rw [eq]
        exact ⟨fibreNat r d,iso_fibreNat hr d,fun _ => rfl⟩
      obtain ⟨t,ht,et⟩ := changeTarget
      apply ih (hf.2 m c) _ (fibreNat l c) t (iso_fibreNat hl c) ht
      intro p k x
      exact Subtype.ext ((sq x.val).trans (et ((fibreNat f c).app x)).symm)

theorem empty_target (f : Hom X Y) (h : ∀ {p k}, Y.pt p k → False) :
    DiscreteCoverage f := by
  induction n with
  | zero => exact fun _ _ => ⟨fun x _ _ => (h (f.app x)).elim,fun y => (h y).elim⟩
  | succ n ih => exact ⟨fun y => (h y).elim,fun _ a => ih _ (fun y => h y.val)⟩

/-- A presentation of Y as a coproduct of diagrams X i. -/
structure Split (X : I → Space.{u} n) (Y : Space.{u} n) where
  inj : ∀ i, Hom (X i) Y
  mono : ∀ i p k, Function.Injective ((inj i).app (p := p) (k := k))
  cover : ∀ {p k} (y : Y.pt p k), ∃ i x, (inj i).app x = y
  separate : ∀ {i j p k} (x : (X i).pt p k) (y : (X j).pt p k),
    (inj i).app x = (inj j).app y → i = j

namespace Split
variable {Z : I → Space.{u} (n+1)} (S : Split Z U)

def layerSplit (m : Nat) : Split (fun i => layer (Z i) m) (layer U m) where
  inj i := ⟨fun x => (S.inj i).app x,fun _ _ _ => (S.inj i).nat _ _ _⟩
  mono i p k := S.mono i (cons m p) k
  cover y := S.cover y
  separate x y h := S.separate x y h

/-- Every fibre over objects of one summand comes from that summand. -/
theorem iso_fibre (i : I) (a : Tuple (Z i) m) : Iso (fibreNat (S.inj i) a) := by
  intro p k
  constructor
  · intro x y e
    exact Subtype.ext (S.mono _ _ _ (congrArg Subtype.val e))
  · intro z
    obtain ⟨j,x,hx⟩ := S.cover z.val
    have e := z.property 0
    rw [← hx,← (S.inj j).nat,← (S.inj i).nat] at e
    have ji := S.separate _ _ e
    subst j
    have h : Over (Z i) a x := by
      intro t
      apply S.mono i _ _
      rw [(S.inj i).nat,(S.inj i).nat,hx]
      exact z.property t
    exact ⟨⟨x,h⟩,Subtype.ext hx⟩

theorem single (a : Tuple U m) {p : Shape n} {k : Nat} (z : (fibre U a).pt p k) :
    ∃ i, ∃ (b : Tuple (Z i) m), (fun t => (S.inj i).app (b t)) = a := by
  obtain ⟨i,x,hx⟩ := S.cover z.val
  refine ⟨i,tuple (Z i) x,?_⟩
  rw [← Over.unique z.property]
  funext t
  unfold tuple
  rw [(S.inj i).nat,hx]
end Split

/-- Maps on the factors of a tuple Segal map. -/
def onEdges (f : Hom U V) (a : Tuple U m) :
    Hom (product (edgeFibre a)) (product (edgeFibre (U := V) (m := m) (fun j => f.app (a j)))) where
  app z i := (fibreNat f (a ∘ (spineEdge i).app)).app (z i)
  nat b s z := funext fun i => (fibreNat f (a ∘ (spineEdge i).app)).nat b s (z i)

theorem edge_square (f : Hom U V) (a : Tuple U m) (x : (fibre U a).pt p k) :
    (segalMap (U := V) (m := m) (fun j => f.app (a j))).app ((fibreNat f a).app x) =
      (onEdges f a).app ((segalMap a).app x) :=
  funext fun i => Subtype.ext (f.nat (join (spineEdge i) (Op.ident p)) (Delta.ident k) x.val).symm

theorem product_iso {A B : I → Space.{u} n} (f : ∀ i, Hom (A i) (B i)) (hf : ∀ i, Iso (f i))
    (p : Shape n) (k : Nat) :
    let g := fun (z : (product A).pt p k) i => (f i).app (z i)
    Function.Injective g ∧ Function.Surjective g := by
  constructor
  · exact fun _ _ e => funext fun i => (hf i p k).1 (congrFun e i)
  · intro y
    obtain ⟨z,hz⟩ := Classical.skolem.mp (fun i => (hf i p k).2 (y i))
    exact ⟨z,funext hz⟩

namespace Split
variable {Z : I → Space.{u} (n+1)} (S : Split Z U)

theorem all_edges (a : Tuple U m) (z : (product (edgeFibre a)).pt p k) :
    ∃ i, ∃ b : Tuple (Z i) m, (fun t => (S.inj i).app (b t)) = a := by
  obtain ⟨i,x,hx⟩ := S.cover (a 0)
  have find (t : Fin (m+1)) : ∃ y, (S.inj i).app y = a t := by
    induction t using Fin.induction with
    | zero => exact ⟨x,hx⟩
    | succ t ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨j,b,hb⟩ := S.single _ (z t)
      have e : (S.inj j).app (b 0) = a t.castSucc := congrFun hb 0
      have h : j = i := S.separate _ _ (e.trans hy.symm)
      subst j
      exact ⟨b 1,congrFun hb 1⟩
  obtain ⟨b,hb⟩ := Classical.skolem.mp find
  exact ⟨i,b,funext hb⟩

include S in
theorem segal (h : ∀ i (b : Tuple (Z i) m), DiscreteCoverage (segalMap b))
    (a : Tuple U m) : DiscreteCoverage (segalMap a) := by
  by_cases e : ∃ p k, Nonempty ((product (edgeFibre a)).pt p k)
  · obtain ⟨p,k,⟨z⟩⟩ := e
    obtain ⟨i,b,rfl⟩ := S.all_edges a z
    refine across (h i b) _ (fibreNat (S.inj i) b) (onEdges (S.inj i) b)
      (S.iso_fibre i b) ?_ (edge_square (S.inj i) b)
    exact product_iso (fun j => fibreNat (S.inj i) (b ∘ (spineEdge j).app))
      (fun j => S.iso_fibre i _)
  · exact empty_target _ (fun y => e ⟨_,_,⟨y⟩⟩)
end Split

/-- Constancy in the last simplicial direction. -/
def IsSet (X : Space n) : Prop :=
  ∀ {p k l} (x : X.pt p k) (s t : Delta l k), vertical X s x = vertical X t x

/-- Recursive Segal tests using actual surjectivity on objects and
all higher tuple fibres. Every outer layer is tested as an object of
the next lower dimension. -/
def Strong : {n : Nat} → Space.{u} n → Prop
  | 0, X => IsSet X
  | n+1, X => Globular X ∧ (∀ m, Strong (n := n) (layer X m)) ∧
      (∀ m (a : Tuple X m), DiscreteCoverage (segalMap a))

theorem strong_sum {Z : I → Space.{u} n} (S : Split Z X) (h : ∀ i, Strong (Z i)) :
    Strong X := by
  induction n with
  | zero =>
    intro p k l x s t
    obtain ⟨i,y,rfl⟩ := S.cover x
    exact ((S.inj i).nat _ s y).symm.trans
      ((congrArg (S.inj i).app (h i y s t)).trans ((S.inj i).nat _ t y))
  | succ n ih =>
    refine ⟨?_,fun m => ih (S.layerSplit m) (fun i => (h i).2.1 m),
        fun m a => S.segal (fun i => (h i).2.2 m) a⟩
    intro p k x
    obtain ⟨i,y,rfl⟩ := S.cover x
    exact Good.map ((h i).1 y) (S.inj i)

/-- The input to the construction uses only strict tuple fibres of X.
No property of the output D is part of the input. -/
def SpineLifts : {n : Nat} → Space.{u} n → Prop
  | 0, _ => True
  | n+1, X => ∀ m (a : Tuple X m), Lifts (segalMap a) ∧
      SpineLifts (n := n) (fibre X a)

def splitD (U : Space (n+1)) (m : Nat) :
    Split (fun a : Tuple U m => D (fibre U a)) (layer (D U) m) where
  inj a := {
    app := fun {p _} t => packDAt a p t
    nat := by
      intro p q k l b s x
      induction x using Quotient.inductionOn with | _ => rfl }
  mono a p _ := packDAt_inj a p
  cover := by
    intro p k x
    exact ⟨_,_,(D_coproduct U m p).1 x⟩
  separate := by
    intro a b p k x y e
    let v := fun t : Pc (H U) (cons m p) => (unpackD U m p t).1
    have f (a : Tuple U m) (x : Pc (H (fibre U a)) p) : v (packDAt a p x) = a :=
      congrArg Sigma.fst ((D_coproduct U m p).2 ⟨a,x⟩)
    exact (f a x).symm.trans ((congrArg v e).trans (f b y))

/-- Simultaneous recursion over all outer layers of the discrete output. -/
theorem strong_D (X : Space n) (h : SpineLifts X) : Strong (D X) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    exact ⟨globular_D X,fun m => strong_sum (splitD X m) (fun a => ih _ (h m a).2),
      fun m => segal_transfer (fun a => (h m a).1)⟩

end WeakUnits.Tamsamani.Recursive
