module
public import WeakUnits.StrictMaps

@[expose] public section

/-!
# Relative maps of strict four-dimensional structures

We distinguish preservation of identity classes from the local comparison
test. The latter tests the original parallel cells in *each* fixed fibre.
Its essential surjectivity clauses concern the target fibres over images
of actual source boundaries. There is no choice of strict unit operations.
-/

namespace WeakUnits.Cells.StrictMap
universe u

/-- A pair of consecutive steps carries every two-sided identity action to
a two-sided identity action for the target relation. -/
def Keeps {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T}
    {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin directions) (h : i.val = d) (R : Parallel U) (R' : Parallel V) : Prop :=
  ∀ a (x : X.X a) (e : Hom U x x), Acts U i h R e →
    Acts V i h R' (x := p.val a x) (q.val _ e)

variable {A B C : Four.{u}} {f : StrictMap A B} {g : StrictMap B C}

/-- Preservation of identity classes in all four degrees, defined even
when not all cells have units. -/
structure Unital (f : StrictMap A B) : Prop where
  one : Keeps (onObjects f.obj) f.one 0 rfl A.rel1 B.rel1
  two : Keeps f.one f.two 1 rfl A.rel2 B.rel2
  three : Keeps f.two f.three 2 rfl A.rel3 B.rel3
  four : Keeps f.three f.four 3 rfl A.equal4 B.equal4

theorem unital_id (A : Four) : Unital (ident A) :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem unital_seq (hf : Unital f) (hg : Unital g) : Unital (f.seq g) :=
  ⟨fun a x e h => hg.one _ _ _ (hf.one a x e h),
   fun a x e h => hg.two _ _ _ (hf.two a x e h),
   fun a x e h => hg.three _ _ _ (hf.three a x e h),
   fun a x e h => hg.four _ _ _ (hf.four a x e h)⟩

open FaceMap.Cover in
theorem projection_unital (P : Resolution A) : Unital (projection P) :=
  ⟨fun _ x e => (P.outer x e).mp,
   fun _ x e => (acts 1 rfl P.p P.q P.detects_two x e).mp,
   fun _ x e => (acts 2 rfl P.q P.r P.detects_three x e).mp,
   fun _ x e => (acts 3 rfl P.r P.t P.detects_four x e).mp⟩

open FaceMap.Cover in
/-- The projection also reflects all four identity actions.
In particular a lift through it need not be checked for units separately. -/
theorem unital_of_projection (P : Resolution B) {f : StrictMap A P.source}
    (h : Unital (f.seq (projection P))) : Unital f :=
  ⟨fun a x e w => (P.outer (f.obj x) (f.one.val _ e)).mpr (h.one a x e w),
   fun a x e w => (acts 1 rfl P.p P.q P.detects_two (f.one.val _ x) (f.two.val _ e)).mpr
     (h.two a x e w),
   fun a x e w => (acts 2 rfl P.q P.r P.detects_three (f.two.val _ x) (f.three.val _ e)).mpr
     (h.three a x e w),
   fun a x e w => (acts 3 rfl P.r P.t P.detects_four (f.three.val _ x) (f.four.val _ e)).mpr
     (h.four a x e w)⟩

/-- A map preserves and reflects a relation and meets every target class.
This test does not presuppose that the relations are equivalences. -/
structure OnFibre {X Y : Type u} (p : X → Y) (R : X → X → Prop) (S : Y → Y → Prop) : Prop where
  detects : ∀ x y, R x y ↔ S (p x) (p y)
  onto : ∀ y, ∃ x, S (p x) y

namespace OnFibre
variable {X Y Z : Type u} {R : X → X → Prop} {S : Y → Y → Prop} {T : Z → Z → Prop}
    {p : X → Y} {q : Y → Z}

theorem of_surjective (hs : Function.Surjective p) (he : Equivalence S)
    (hd : ∀ x y, R x y ↔ S (p x) (p y)) : OnFibre p R S := by
  refine ⟨hd, ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨x,he.refl _⟩

theorem refl (he : Equivalence R) : OnFibre id R R :=
  ⟨fun _ _ => Iff.rfl, fun x => ⟨x,he.refl _⟩⟩

theorem seq (hp : OnFibre p R S) (hq : OnFibre q S T) (he : Equivalence T) :
    OnFibre (fun x => q (p x)) R T := by
  refine ⟨fun x y => (hp.detects x y).trans (hq.detects _ _), ?_⟩
  intro z
  obtain ⟨y,hy⟩ := hq.onto z
  obtain ⟨x,hx⟩ := hp.onto y
  exact ⟨x,he.trans ((hq.detects _ _).mp hx) hy⟩

theorem cancel (hq : OnFibre q S T) (hpq : OnFibre (fun x => q (p x)) R T) :
    OnFibre p R S := by
  refine ⟨fun x y => (hpq.detects x y).trans (hq.detects _ _).symm, ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hpq.onto (q y)
  exact ⟨x,(hq.detects _ _).mpr hx⟩

end OnFibre

/-- The object relation is isomorphism in the outer truncation when the
truncations exist. -/
def rel0 (A : Four) : A.O → A.O → Prop := Adjacent A.one ⟨0,Nat.zero_lt_succ 3⟩ rfl A.rel1 PUnit.unit

/-- Comparison at every prescribed boundary, including the empty boundary
of objects. At the top, comparison modulo equality is literal bijectivity. -/
structure Weak (f : StrictMap A B) : Prop where
  obj : OnFibre f.obj (rel0 A) (rel0 B)
  one : ∀ a, OnFibre (f.one.val a) (A.rel1 a) (B.rel1 _)
  two : ∀ a, OnFibre (f.two.val a) (A.rel2 a) (B.rel2 _)
  three : ∀ a, OnFibre (f.three.val a) (A.rel3 a) (B.rel3 _)
  four : ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a)

theorem weak_id (c : Coherent A) : Weak (ident A) :=
  ⟨OnFibre.refl (c.one.lower.eqv _),fun _ => OnFibre.refl (c.two.lower.eqv _),
   fun _ => OnFibre.refl (c.three.lower.eqv _),fun _ => OnFibre.refl (c.top.lower.eqv _),
   fun _ => ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩⟩⟩

theorem weak_seq (c : Coherent C) (hf : Weak f) (hg : Weak g) : Weak (f.seq g) :=
  ⟨hf.obj.seq hg.obj (c.one.lower.eqv _),
   fun a => (hf.one a).seq (hg.one _) (c.two.lower.eqv _),
   fun a => (hf.two a).seq (hg.two _) (c.three.lower.eqv _),
   fun a => (hf.three a).seq (hg.three _) (c.top.lower.eqv _),
   fun a => ⟨fun _ _ h => (hf.four a).1 ((hg.four _).1 h), by
     intro z
     obtain ⟨y,rfl⟩ := (hg.four (f.three.next.map a)).2 z
     obtain ⟨x,rfl⟩ := (hf.four a).2 y
     exact ⟨x,rfl⟩⟩⟩

/-- Preservation and reflection by the second map suffice for right cancellation.
No transitivity or coherence hypotheses are needed here. -/
theorem weak_cancel (hg : Weak g) (hfg : Weak (f.seq g)) : Weak f :=
  ⟨hg.obj.cancel hfg.obj,fun a => (hg.one _).cancel (hfg.one a),
   fun a => (hg.two _).cancel (hfg.two a),
   fun a => (hg.three _).cancel (hfg.three a),
   fun a => ⟨fun _ _ h => (hfg.four a).1 (congrArg (g.four.val _) h), by
     intro y
     obtain ⟨x,hx⟩ := (hfg.four a).2 (g.four.val _ y)
     exact ⟨x,(hg.four _).1 hx⟩⟩⟩

theorem projection_weak (P : Resolution A) (c : Coherent A) : Weak (projection P) :=
  ⟨OnFibre.of_surjective (fun x => ⟨x,rfl⟩) (c.one.lower.eqv _)
     (FaceMap.Cover.descend 0 rfl A.bottom P.p P.detects_one PUnit.unit),
   fun a => OnFibre.of_surjective (P.p.onto a) (c.two.lower.eqv _) (P.detects_one a),
   fun a => OnFibre.of_surjective (P.q.onto a) (c.three.lower.eqv _) (P.detects_two a),
   fun a => OnFibre.of_surjective (P.r.onto a) (c.top.lower.eqv _) (P.detects_three a),
   fun a => ⟨P.faithful a,P.t.onto a⟩⟩

end WeakUnits.Cells.StrictMap
