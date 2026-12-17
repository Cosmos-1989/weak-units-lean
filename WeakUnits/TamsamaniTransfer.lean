module
public import WeakUnits.TamsamaniProducts

@[expose] public section

/-!
# Lifting on strict tuple fibres

For a map of multisimplicial spaces lifting against every subpresheaf
inclusion, the induced map on strict tuple fibres has the same lifting
property. For B an inner test diagram, the outer test is Δ[m] ⊠ B.
The subdiagram is the union of the part over A ⊆ B with all the constant
outer simplices. It is the pushout product with the outer vertex inclusion.

In the injective model the input condition is the right lifting property
of a trivial fibration. No model structure is needed for this implication.
In particular it does not follow here merely from a weak equivalence.
-/

namespace WeakUnits.Tamsamani.Transfer
open WeakUnits.Components
universe u

variable {n m r j k l : Nat} {p q : Shape n} {B X Y : Space.{u} n}

/-- A subpresheaf specified as a stable predicate in all directions. -/
structure Part (B : Space n) where
  has : ∀ {p k}, B.pt p k → Prop
  stable : ∀ {p q k l} (b : Op p q) (s : Delta k l) {x : B.pt q l},
    has x → has (B.res b s x)

def Part.obj (A : Part B) : Space n where
  pt p k := {x : B.pt p k // A.has x}
  res b s x := ⟨_,A.stable b s x.property⟩
  ident x := Subtype.ext (B.ident x.val)
  comp b c s t x := Subtype.ext (B.comp b c s t x.val)

/-- Lifting against every inclusion of subpresheaves, including ∅ → B. -/
def Lifts (f : Hom X Y) : Prop :=
  ∀ (B : Space.{u} n) (A : Part B) (g : Hom A.obj X) (h : Hom B Y),
    (∀ {p k} (x : A.obj.pt p k), f.app (g.app x) = h.app x.val) →
    ∃ w : Hom B X, (∀ {p k} (x : A.obj.pt p k), w.app x.val = g.app x) ∧
      ∀ {p k} (x : B.pt p k), f.app (w.app x) = h.app x

/-- External product of the outer representable with an inner test. -/
def tensor (m : Nat) (B : Space n) : Space (n+1) where
  pt p k := Delta p.1 m × B.pt p.2 k
  res b s x := (b.1.comp x.1,B.res b.2 s x.2)
  ident x := Prod.ext rfl (B.ident x.2)
  comp b c s t x := Prod.ext rfl (B.comp b.2 c.2 s t x.2)

def Const (d : Delta j m) := ∀ i, d.app i = d.app 0

theorem Const.pre {d : Delta j m} (h : Const d) (e : Delta r j) : Const (e.comp d) :=
  fun i => (h (e.app i)).trans (h (e.app 0)).symm

/-- Union over A and the outer vertices. -/
def box (m : Nat) (A : Part B) : Part (tensor m B) where
  has x := A.has x.2 ∨ Const x.1
  stable b s _ := Or.imp (A.stable b.2 s) (fun e => e.pre b.1)

section TupleFibre
variable {U V : Space.{u} (n+1)} {a : Tuple U m}

def eval (U : Space (n+1)) (d : Delta j m) (x : U.pt (cons m p) k) :
    U.pt (cons j p) k := U.res (join d (Op.ident p)) (Delta.ident k) x

def vertex (a : Tuple U m) (d : Delta j m) (p : Shape n) (k : Nat) :
    U.pt (cons j p) k :=
  U.res (Op.drop (cons j p)) (Delta.drop k) (a (d.app 0))

theorem eval_const {d : Delta j m} (h : Const d) (x : (fibre U a).pt p k) :
    eval U d x.val = vertex a d p k := by
  have e := congrArg (U.res (join (Delta.drop j) (Op.ident p)) (Delta.ident k))
    (x.property (d.app 0))
  rw [U.comp,U.comp] at e
  change U.res (join ((Delta.drop j).comp (Delta.point (d.app 0)))
    (Op.comp (Op.ident p) (Op.ident p))) (Delta.ident k) x.val =
    U.res (join (Delta.drop j) (Op.comp (Op.ident p) (Op.drop p))) (Delta.drop k)
      (a (d.app 0)) at e
  have de : (Delta.drop j).comp (Delta.point (d.app 0)) = d :=
    Delta.ext fun i => (h i).symm
  rw [Op.id_comp,Op.id_comp,de] at e
  exact e

theorem vertex_res {d : Delta j m} (h : Const d) (e : Delta r j) (b : Op p q) (s : Delta k l) :
    U.res (join e b) s (vertex a d q l) = vertex a (e.comp d) p k := by
  unfold vertex
  change U.res (join e b) s
    (U.res (Op.drop (cons j q)) (Delta.drop l) (a (d.app 0))) = _
  refine (U.comp (join e b) (Op.drop (cons j q)) s (Delta.drop l) (a (d.app 0))).trans ?_
  have eq := congrArg (fun op => U.res op (Delta.drop k) (a (d.app 0)))
    (Op.comp_drop (join e b))
  exact eq.trans (congrArg (fun i => U.res (Op.drop (cons r p)) (Delta.drop k) (a i))
    (h (e.app 0)).symm)

/-- Transpose the bottom of a lifting square by outer representability. -/
def transpose (g : Hom B (fibre U a)) : Hom (tensor m B) U where
  app x := eval U x.1 (g.app x.2).val
  nat := by
    rintro ⟨r,p⟩ ⟨j,q⟩ k l ⟨e,b⟩ s ⟨d,y⟩
    change eval U (e.comp d) (g.app (B.res b s y)).val =
      U.res (join e b) s (eval U d (g.app y).val)
    rw [g.nat]
    change U.res (join (e.comp d) (Op.ident p)) (Delta.ident k)
      (U.res (join (Delta.ident m) b) s (g.app y).val) =
      U.res (join e b) s (U.res (join d (Op.ident q)) (Delta.ident l) (g.app y).val)
    rw [U.comp,U.comp]
    change U.res (join (e.comp d) (Op.comp (Op.ident p) b)) s (g.app y).val =
      U.res (join (e.comp d) (Op.comp b (Op.ident q))) s (g.app y).val
    rw [Op.id_comp,Op.comp_id]

variable {A : Part B} (g : Hom A.obj (fibre U a))

/-- The two partial maps agree on the intersection by the fibre condition. -/
noncomputable def patch (d : Delta j m) (y : B.pt p k) : U.pt (cons j p) k := by
  classical
  exact if h : A.has y then eval U d (g.app ⟨y,h⟩).val else vertex a d p k

theorem patch_in (d : Delta j m) (y : B.pt p k) (h : A.has y) :
    patch g d y = eval U d (g.app ⟨y,h⟩).val := by
  unfold patch
  rw [dite_eq_left h]

theorem patch_const {d : Delta j m} (y : B.pt p k) (h : Const d) :
    patch g d y = vertex a d p k := by
  unfold patch
  split
  · exact eval_const h _
  · rfl

noncomputable def partialMap : Hom (box m A).obj U where
  app x := patch g x.val.1 x.val.2
  nat := by
    rintro ⟨r,p⟩ ⟨j,q⟩ k l ⟨e,b⟩ s ⟨⟨d,y⟩,h⟩
    change patch g (e.comp d) (B.res b s y) = U.res (join e b) s (patch g d y)
    change A.has y ∨ Const d at h
    rcases h with ha | hd
    · rw [patch_in _ _ _ (A.stable b s ha),patch_in _ _ _ ha]
      exact (transpose g).nat (join e b) s (d,⟨y,ha⟩)
    · rw [patch_const g _ (hd.pre e),patch_const g _ hd,vertex_res hd]


theorem commutes (f : Hom U V) (h : Hom B (fibre V (fun i => f.app (a i))))
    (sq : ∀ {p k} (x : A.obj.pt p k), (fibreNat f a).app (g.app x) = h.app x.val)
    {p k} (x : (box m A).obj.pt p k) :
    f.app ((partialMap g).app x) = (transpose h).app x.val := by
  obtain ⟨j,q⟩ := p
  obtain ⟨⟨d,y⟩,hy⟩ := x
  change f.app (patch g d y) = eval V d (h.app y).val
  change A.has y ∨ Const d at hy
  rcases hy with ha | hd
  · rw [patch_in _ _ _ ha,← sq ⟨y,ha⟩]
    exact f.nat _ _ _
  · rw [patch_const _ _ hd,eval_const hd]
    exact f.nat _ _ _

/-- An arbitrary inner lifting problem over one strict tuple has a
solution by applying outer lifting to the union in box. -/
theorem tuple_lifts {f : Hom U V} (hf : Lifts f) (a : Tuple U m) :
    Lifts (fibreNat f a) := by
  intro B A g h sq
  obtain ⟨w,prior,proj⟩ :=
    hf (tensor m B) (box m A) (partialMap g) (transpose h) (commutes g f h sq)
  have over {q k} (x : B.pt q k) :
      Over U a (w.app (p := cons m q) (k := k) (Delta.ident m,x)) := by
    intro i
    refine (w.nat (join (Delta.point i) (Op.ident q)) (Delta.ident k) (Delta.ident m,x)).symm.trans ?_
    have hc : Const (Delta.point i) := fun _ => rfl
    let t : (box m A).obj.pt (cons 0 q) k := ⟨(Delta.point i,x),Or.inr hc⟩
    change w.app (p := cons 0 q) (k := k) (Delta.point i,B.res (Op.ident q) (Delta.ident k) x) = _
    refine (congrArg (fun y => w.app (p := cons 0 q) (k := k) (Delta.point i,y)) (B.ident x)).trans ?_
    rw [Delta.to_zero (Delta.ident 0)]
    exact (prior t).trans (patch_const g x hc)
  let result : Hom B (fibre U a) := {
    app := fun x => ⟨_,over x⟩
    nat := by
      intro p q k l b s x
      exact Subtype.ext (w.nat (join (Delta.ident m) b) s (Delta.ident m,x))
  }
  refine ⟨result,?_,?_⟩
  · intro p k x
    let z : (box m A).obj.pt (cons m p) k := ⟨(Delta.ident m,x.val),Or.inl x.property⟩
    exact Subtype.ext ((prior z).trans ((patch_in g (Delta.ident m) x.val x.property).trans
      (U.ident (g.app x).val)))
  · intro p k x
    exact Subtype.ext ((proj (p := cons m p) (k := k) (Delta.ident m,x)).trans
      (V.ident (h.app x).val))

end TupleFibre
end WeakUnits.Tamsamani.Transfer

namespace WeakUnits.Tamsamani.Transfer
open WeakUnits.Components
universe u
variable {n k l : Nat} {X Y B : Space.{u} n}

/-- Empty lifting datum. -/
def empty (Y : Space n) : Part Y where
  has _ := False
  stable _ _ _ := id

/-- Global strict section, hence surjectivity in every multidegree. -/
theorem section_of_lifts {f : Hom X Y} (hf : Lifts f) :
    ∃ s : Hom Y X, ∀ {p k} (y : Y.pt p k), f.app (s.app y) = y := by
  let g : Hom (empty Y).obj X := {
    app := fun x => False.elim x.property
    nat := fun _ _ x => False.elim x.property
  }
  obtain ⟨w,_,h⟩ := hf Y (empty Y) g (Hom.id Y) (fun x => False.elim x.property)
  exact ⟨w,h⟩

def cylinder (B : Space n) : Space n where
  pt p k := Delta k 1 × B.pt p k
  res b s x := (s.comp x.1,B.res b s x.2)
  ident x := Prod.ext rfl (B.ident x.2)
  comp b c s t x := Prod.ext rfl (B.comp b c s t x.2)

def ends (B : Space n) : Part (cylinder B) where
  has x := Const x.1
  stable _ s _ h := Const.pre h s

def select (g h : Hom B X) (i : Fin 2) := if i.val = 0 then g else h

def endpointMap (g h : Hom B X) : Hom (ends B).obj X where
  app z := (select g h (z.val.1.app 0)).app z.val.2
  nat := by
    rintro p q k l b s ⟨⟨d,y⟩,hd⟩
    change (select g h (d.app (s.app 0))).app (B.res b s y) =
      X.res b s ((select g h (d.app 0)).app y)
    rw [hd (s.app 0),Hom.nat]

/-- Two lifts have a vertical simplicial homotopy over the base, with
a single natural transformation witnessing it across all horizontal shapes. -/
theorem homotopy {f : Hom X Y} (hf : Lifts f) (g h : Hom B X)
    (eq : ∀ {p k} (x : B.pt p k), f.app (g.app x) = f.app (h.app x)) :
    ∃ w : Hom (cylinder B) X,
      (∀ {p k} (i : Fin 2) (x : B.pt p k),
        w.app (p := p) (k := k) ((Delta.drop k).comp (Delta.point i), x) =
          (select g h i).app x) ∧
      ∀ {p k} (z : (cylinder B).pt p k), f.app (w.app z) = f.app (g.app z.2) := by
  let e : Hom (cylinder B) B := ⟨fun z => z.2,fun _ _ _ => rfl⟩
  let b := e.comp (g.comp f)
  have square {p k} (z : (ends B).obj.pt p k) :
      f.app ((endpointMap g h).app z) = b.app z.val := by
    change f.app ((select g h (z.val.1.app 0)).app z.val.2) = f.app (g.app z.val.2)
    unfold select
    split
    · rfl
    · exact (eq z.val.2).symm
  obtain ⟨w,hw,hb⟩ := hf (cylinder B) (ends B) (endpointMap g h) b square
  refine ⟨w,?_,hb⟩
  intro p k i x
  exact hw (p := p) (k := k) ⟨((Delta.drop k).comp (Delta.point i), x),fun _ => rfl⟩

/-- The section is an inverse on every set of vertical components. -/
theorem pc_bijective {f : Hom X Y} (hf : Lifts f) (p : Shape n) :
    Function.Injective (pcMap f p) ∧ Function.Surjective (pcMap f p) := by
  obtain ⟨s,hs⟩ := section_of_lifts hf
  obtain ⟨w,hw,_⟩ := homotopy hf (Hom.id X) (f.comp s) (fun x => (hs (f.app x)).symm)
  have conn (x : X.pt p 0) : (edges X p).edge x (s.app (f.app x)) := by
    let z := X.res (Op.ident p) (Delta.drop 1) x
    have vert (i : Fin 2) : atVertex X i z = x := by
      unfold atVertex z
      rw [X.comp,Op.id_comp,Delta.comp_drop,← Delta.to_zero (Delta.ident 0),X.ident]
    let t := w.app (p := p) (k := 1) (Delta.ident 1,z)
    have side (i : Fin 2) : atVertex X i t = (select (Hom.id X) (f.comp s) i).app x := by
      refine (w.nat (Op.ident p) (Delta.point i) (Delta.ident 1,z)).symm.trans ?_
      have e := congrArg (fun y => w.app (p := p) (k := 0) (Delta.point i,y)) (vert i)
      exact e.trans (hw i x)
    exact ⟨t,side 0,side 1⟩
  have inv : Function.LeftInverse (pcMap s p) (pcMap f p) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound (Path.rev (Path.step (conn x)))
  refine ⟨inv.injective,?_⟩
  intro y
  induction y using Quotient.inductionOn with
  | _ y => exact ⟨cls X (s.app y),congrArg (cls Y) (hs y)⟩

/-- A recursive coverage test. At each positive dimension there is a
surjection on objects and the same test holds on every prescribed tuple
fibre. Dimension zero uses a bijection of components. -/
def Covers : {n : Nat} → {X Y : Space.{u} n} → Hom X Y → Prop
  | 0, _, _, f => Function.Injective (pcMap f (zero 0)) ∧
      Function.Surjective (pcMap f (zero 0))
  | n+1, X, _, f => Function.Surjective (f.app (p := zero (n+1)) (k := 0)) ∧
      ∀ m (a : Tuple X m), Covers (n := n) (fibreNat f a)

theorem recursive_coverage {f : Hom X Y} (hf : Lifts f) : Covers f := by
  induction n with
  | zero => exact pc_bijective hf (zero 0)
  | succ n ih =>
    obtain ⟨s,hs⟩ := section_of_lifts hf
    exact ⟨fun y => ⟨s.app y,hs y⟩,fun m a => ih (tuple_lifts hf a)⟩

end WeakUnits.Tamsamani.Transfer

namespace WeakUnits.Tamsamani.Transfer
open WeakUnits.Components
universe u
variable {n m k : Nat} {p q : Shape n} {X Y : Space.{u} n} {U V : Space.{u} (n+1)}

/-- Object vertices survive globular restriction. -/
def objVertex (X : Space n) (x : X.pt (zero n) 0) : (H X).pt (zero n) 0 :=
  ⟨x,by
    intro p k a b _ s t
    have ac := (Op.to_zero a).trans (Op.to_zero b).symm
    have st := (Delta.to_zero s).trans (Delta.to_zero t).symm
    rw [ac,st]⟩

def dobj (X : Space n) (x : X.pt (zero n) 0) : (D X).pt (zero n) 0 :=
  cls (H X) (objVertex X x)

theorem object_bijective (U : Space (n+1)) :
    Function.Injective (dobj U) ∧ Function.Surjective (dobj U) := by
  have const {x y : (H U).pt (zero (n+1)) 0} (h : Path (edges (H U) (zero (n+1))) x y) :
      x = y := by
    induction h with
    | step h =>
      obtain ⟨z,rfl,rfl⟩ := h
      exact globular_H U z _ _ ⟨rfl,Or.inl rfl⟩ _ _
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh => exact ih.trans jh
  constructor
  · intro x y e
    exact congrArg Subtype.val (const (Quotient.exact e))
  · intro x
    induction x using Quotient.inductionOn with | _ v => exact ⟨v.val,rfl⟩

def dtuple (a : Tuple U m) : Tuple (D U) m := fun i => dobj U (a i)

theorem pack_over (a : Tuple U m) (z : Pc (H (fibre U a)) p) :
    Over (D U) (p := p) (k := k) (dtuple a) (packDAt a p z) := by
  induction z using Quotient.inductionOn with
  | _ v =>
    intro i
    apply congrArg (cls (H U))
    have e := v.val.property i
    rw [← Delta.to_zero (Delta.ident 0)] at e
    exact Subtype.ext e

theorem pack_fibre {a : Tuple U m} (z : Pc (H U) (cons m p)) (h : Over (D U)
    (p := p) (k := k) (dtuple a) z) :
    ∃ y, packDAt a p y = z := by
  have aux : ∃ v, packD U m p v = z :=
    ⟨unpackD U m p z,(D_coproduct U m p).1 z⟩
  obtain ⟨⟨b,t⟩,rfl⟩ := aux
  have tags : dtuple b = dtuple a :=
    (Over.unique (pack_over (k := k) b t)).symm.trans (Over.unique h)
  have e : b = a := funext fun i => (object_bijective U).1 (congrFun tags i)
  subst b
  exact ⟨t,rfl⟩

/-- D preserves prescribed strict outer tuple fibres up to isomorphism. -/
def toFibre (a : Tuple U m) : Hom (D (fibre U a)) (fibre (D U) (dtuple a)) where
  app := fun {p k} z => ⟨packDAt a p z,pack_over a z⟩
  nat := by
    intro p q k l b s z
    induction z using Quotient.inductionOn with | _ => rfl

def Iso (e : Hom X Y) : Prop := ∀ p k,
    Function.Injective (e.app (p := p) (k := k)) ∧
    Function.Surjective (e.app (p := p) (k := k))

theorem iso_toFibre (a : Tuple U m) : Iso (toFibre a) := by
  intro p k
  constructor
  · intro z t h
    exact packDAt_inj a p (congrArg Subtype.val h)
  · intro z
    obtain ⟨y,hy⟩ := pack_fibre z.val z.property
    exact ⟨y,Subtype.ext hy⟩

theorem iso_comp {Z : Space.{u} n} {e : Hom X Y} {f : Hom Y Z} (he : Iso e) (hf : Iso f) :
    Iso (e.comp f) :=
  fun p k => ⟨(hf p k).1.comp (he p k).1,(hf p k).2.comp (he p k).2⟩

theorem iso_fibreNat {e : Hom U V} (he : Iso e) (a : Tuple U m) : Iso (fibreNat e a) := by
  intro p k
  constructor
  · intro x y eq
    exact Subtype.ext ((he _ _).1 (congrArg Subtype.val eq))
  · intro z
    obtain ⟨x,hx⟩ := (he _ _).2 z.val
    have h : Over U a x := by
      intro i
      apply (he _ _).1
      rw [e.nat,e.nat,hx]
      exact z.property i
    exact ⟨⟨x,h⟩,Subtype.ext hx⟩

end WeakUnits.Tamsamani.Transfer

namespace WeakUnits.Tamsamani.Transfer
universe u
variable {n m : Nat} {X Y A B : Space.{u} n}

/-- Recursive coverage for discrete outputs, with honest levelwise
bijections at dimension zero. -/
def DiscreteCoverage : {n : Nat} → {A B : Space.{u} n} → Hom A B → Prop
  | 0, _, _, g => Iso g
  | n+1, A, _, g => Function.Surjective (g.app (p := zero (n+1)) (k := 0)) ∧
      ∀ m (a : Tuple A m), DiscreteCoverage (n := n) (fibreNat g a)

theorem across_square {C E F G : Type u} {a : C → E} {b : F → G}
    {l : C → F} {r : E → G} (hl : Function.Injective l ∧ Function.Surjective l)
    (hr : Function.Injective r ∧ Function.Surjective r)
    (ha : Function.Injective a ∧ Function.Surjective a)
    (sq : ∀ z, b (l z) = r (a z)) : Function.Injective b ∧ Function.Surjective b := by
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := hl.2 x
    obtain ⟨y,rfl⟩ := hl.2 y
    rw [sq,sq] at e
    exact congrArg l (ha.1 (hr.1 e))
  · intro y
    obtain ⟨z,rfl⟩ := hr.2 y
    obtain ⟨x,rfl⟩ := ha.2 z
    exact ⟨l x,sq x⟩

theorem zero_comparison (X : Space 0) (p : Shape 0) :
    Function.Injective (pcMap (inclusion X) p) ∧ Function.Surjective (pcMap (inclusion X) p) := by
  let g := pcMap (lift (zero_good _) (Hom.id X)) p
  have l : Function.LeftInverse g (pcMap (inclusion X) p) := by
    intro z
    induction z using Quotient.inductionOn with | _ => rfl
  refine ⟨l.injective,fun z => ⟨g z,?_⟩⟩
  induction z using Quotient.inductionOn with | _ => rfl

theorem iso_zero {X Y : Space.{u} 0} {f : Hom X Y} (hf : Lifts f) : Iso (mapD f) := by
  intro p k
  have eq (x : Pc (H X) p) :
      pcMap (inclusion Y) p (pcMap (mapH f) p x) =
        pcMap f p (pcMap (inclusion X) p x) := by
    induction x using Quotient.inductionOn with | _ => rfl
  constructor
  · intro x y e
    apply (zero_comparison X p).1
    apply (pc_bijective hf p).1
    refine (eq x).symm.trans (Eq.trans ?_ (eq y))
    exact congrArg (pcMap (inclusion Y) p) e
  · intro y
    obtain ⟨x,hx⟩ := (pc_bijective hf p).2 (pcMap (inclusion Y) p y)
    obtain ⟨t,rfl⟩ := (zero_comparison X p).2 x
    exact ⟨t,(zero_comparison Y p).1 ((eq t).trans hx)⟩

theorem comparison {f : Hom X Y} (hf : Lifts f) (g : Hom A B)
    (l : Hom (D X) A) (r : Hom (D Y) B) (hl : Iso l) (hr : Iso r)
    (sq : ∀ {p k} (x : (D X).pt p k), g.app (l.app x) = r.app ((mapD f).app x)) :
    DiscreteCoverage g := by
  induction n with
  | zero =>
    exact fun p k => across_square (hl p k) (hr p k) (iso_zero hf p k) (fun z => sq z)
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨t,rfl⟩ := (hr _ _).2 y
      obtain ⟨v,rfl⟩ := (object_bijective Y).2 t
      obtain ⟨s,hs⟩ := section_of_lifts hf
      refine ⟨l.app (dobj X (s.app v)),(sq _).trans ?_⟩
      exact congrArg (fun z => r.app (dobj Y z)) (hs v)
    · intro m a
      obtain ⟨b,he⟩ := Classical.skolem.mp
        (fun i => (hl (zero (n+1)) 0).2 (a i))
      obtain ⟨c,hc⟩ := Classical.skolem.mp
        (fun i => (object_bijective X).2 (b i))
      let u := (toFibre (m := m) (U := X) c).comp (fibreNat l (dtuple c))
      let d : Tuple Y m := fun i => f.app (c i)
      let v := (toFibre d).comp (fibreNat r (dtuple d))
      have hu : Iso u := iso_comp (iso_toFibre c) (iso_fibreNat hl (dtuple c))
      have hv : Iso v := iso_comp (iso_toFibre d) (iso_fibreNat hr (dtuple d))
      have ae : (fun i => l.app (dtuple c i)) = a :=
        funext fun i => (congrArg (fun z => l.app (p := zero (n+1)) (k := 0) z)
          (hc i)).trans (he i)
      subst a
      have eq : (fun i => g.app (l.app (dtuple c i))) = (fun i => r.app (dtuple d i)) :=
        funext fun i => sq (dtuple c i)
      have changeTarget : ∃ t : Hom (D (fibre Y d))
          (fibre B (fun i => g.app (l.app (dtuple c i)))), Iso t ∧
          ∀ {p k} (x : (D (fibre Y d)).pt p k), (t.app x).val = (v.app x).val := by
        rw [eq]
        exact ⟨v,hv,fun _ => rfl⟩
      obtain ⟨t,ht,et⟩ := changeTarget
      apply ih (tuple_lifts hf c) _ u t hu ht
      intro p k x
      apply Subtype.ext
      refine Eq.trans ?_ (et _).symm
      induction x using Quotient.inductionOn with
      | _ z => exact sq (p := cons m p) (k := k) (cls (H X) (assemble c z))

/-- Transfer to the actual discrete construction. In each nested fibre
the target objects have preimages, and at the final discrete layer the
map is an isomorphism. -/
theorem mapD_coverage {f : Hom X Y} (hf : Lifts f) : DiscreteCoverage (mapD f) := by
  have ident (Z : Space.{u} n) : Iso (Hom.id Z) :=
    fun _ _ => ⟨fun _ _ h => h,fun y => ⟨y,rfl⟩⟩
  exact comparison hf (mapD f) (Hom.id _) (Hom.id _) (ident _) (ident _) (fun _ => rfl)

end WeakUnits.Tamsamani.Transfer

namespace WeakUnits.Tamsamani.Transfer
universe u
variable {n m : Nat} {U : Space.{u} (n+1)}

/-- Restriction to consecutive outer edges of a tuple, in any dimension. -/
def spineEdge (i : Fin m) : Delta 1 m := Delta.edge i.castSucc i.succ (Nat.le_succ i.val)

def edgeFibre (a : Tuple U m) (i : Fin m) := fibre U (a ∘ (spineEdge i).app)

def segalMap (a : Tuple U m) : Hom (fibre U a) (product (edgeFibre a)) where
  app z i := (fibreMap U a (spineEdge i)).app z
  nat b s z := funext fun i => (fibreMap U a (spineEdge i)).nat b s z

def compareEdges (a : Tuple U m) :
    Hom (D (product (edgeFibre a))) (product (edgeFibre (dtuple a))) where
  app z i := (toFibre (U := U) (a ∘ (spineEdge i).app)).app ((tupleD (edgeFibre a)).app z i)
  nat := by
    intro p q k l b s z
    funext i
    have h := (tupleD (edgeFibre a)).nat b s z
    exact (congrArg (toFibre (U := U) (a ∘ (spineEdge i).app)).app (congrFun h i)).trans
      ((toFibre (U := U) (a ∘ (spineEdge i).app)).nat b s _)

theorem iso_compareEdges (a : Tuple U m) : Iso (compareEdges a) := by
  intro p k
  have hp := D_products (edgeFibre a) (List.finRange m) (by simp) p k
  constructor
  · intro x y e
    apply hp.1
    funext i
    exact (iso_toFibre (U := U) (a ∘ (spineEdge i).app) p k).1 (congrFun e i)
  · intro z
    obtain ⟨v,hv⟩ := Classical.skolem.mp fun i =>
      (iso_toFibre (U := U) (a ∘ (spineEdge i).app) p k).2 (z i)
    obtain ⟨x,ex⟩ := hp.2 v
    exact ⟨x,funext fun i =>
      (congrArg (toFibre (U := U) (a ∘ (spineEdge i).app)).app (congrFun ex i)).trans
        (hv i)⟩

/-- Specialization to the actual Segal maps of D. It suffices to have
lifting for the strict Segal restrictions over object tuples in U. -/
theorem segal_transfer (hf : ∀ (a : Tuple U m), Lifts (segalMap a)) (b : Tuple (D U) m) :
    DiscreteCoverage (segalMap b) := by
  obtain ⟨a,ha⟩ := Classical.skolem.mp (fun i => (object_bijective U).2 (b i))
  have eq : dtuple (U := U) a = b := funext ha
  subst b
  apply comparison (hf a) _ (toFibre a) (compareEdges a) (iso_toFibre a) (iso_compareEdges a)
  intro p k x
  induction x using Quotient.inductionOn with
  | _ z => rfl

end WeakUnits.Tamsamani.Transfer
