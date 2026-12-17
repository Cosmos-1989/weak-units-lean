module
public import WeakUnits.TamRecTruncation

@[expose] public section

/-!
# Identification of the Tamsamani equivalence test

Every map of diagrams induces a functor of ordinary truncations.
Recursive equivalences induce ordinary equivalences. Full faithfulness
of the induced functor reflects object isomorphisms, closing the
induction required for the construction of truncations.
-/
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer WeakUnits
universe u
variable {n m : Nat} {X Y : Space.{u} n} {U V : Space.{u} (n+1)}
    {x y z : Obj U}

def layerMap (f : Hom U V) (m : Nat) : Hom (layer U m) (layer V m) :=
  ⟨fun t => f.app t,fun _ _ _ => f.nat _ _ _⟩

theorem map_over (f : Hom U V) {s : Cell U 1} (h : Over U (pair U x y) s) :
    Over V (pair V (f.app x) (f.app y)) (f.app s) := by
  rw [← pair_nat]
  exact ((fibreNat f (pair U x y)).app (p := zero n) (k := 0) ⟨s,h⟩).property

def mapArrow (f : Hom U V) (a : Arrow U x y) : Arrow V (f.app x) (f.app y) :=
  ⟨clMap (layerMap f 1) a.val,by
    obtain ⟨s,e⟩ := a.property
    rw [← e]
    exact ⟨⟨_,map_over f s.property⟩,rfl⟩⟩

theorem map_face (f : Hom U V) (t : Cell U m) (d : Delta 1 m) :
    label V (pull V d (f.app t)) = clMap (layerMap f 1) (label U (pull U d t)) :=
  congrArg (label V) (f.nat _ _ _).symm

noncomputable def truncMap (ih : Reflected.{u} n) (a : T U) (b : T V) (f : Hom U V) :
    Ordinary.Fun (trunc ih a) (trunc ih b) where
  obj x := f.app x
  map := mapArrow f
  one x := Subtype.ext (map_face f (m := 0) x (Delta.drop 1)).symm
  mul := by
    intro x y z g k
    obtain ⟨t,u,v⟩ := hit_two a g k
    have l := (map_face f t (spineEdge 0)).trans (congrArg (clMap (layerMap f 1)) u)
    have r := (map_face f t (spineEdge 1)).trans (congrArg (clMap (layerMap f 1)) v)
    have e := (map_face f t diag).trans
      (congrArg (clMap (layerMap f 1)) (mul_face ih a g k t u v))
    exact Subtype.ext (e.symm.trans (mul_face ih b (mapArrow f g) (mapArrow f k) _ l r))

theorem hits {f : Hom X Y} (h : DK f) (y : Obj Y) :
    ∃ x : Obj X, Eqv Y (f.app x) y := by
  cases n with
  | zero =>
    obtain ⟨x,rfl⟩ := (h _ _).2 y
    exact ⟨x,refl _⟩
  | succ => exact h.1 y

theorem map_bijective (ih : Reflected.{u} n) (a : T U) (b : T V) (f : Hom U V)
    (w : ∀ t : Tuple U 1, DK (fibreNat f t)) (x y : Obj U) :
    Function.Injective (mapArrow f (x := x) (y := y)) ∧
    Function.Surjective (mapArrow f (x := x) (y := y)) := by
  let t := pair U x y
  let u : Tuple V 1 := fun i => f.app (t i)
  have h : T (fibre V u) := fibre_T b u
  constructor
  · intro g k e
    obtain ⟨s,hs⟩ := g.property
    obtain ⟨r,hr⟩ := k.property
    have q : clMap (layerMap f 1) g.val = clMap (layerMap f 1) k.val :=
      congrArg Subtype.val e
    rw [← hs,← hr] at q
    have j := eqv_pull ((fibreNat f t).app s) ((fibreNat f t).app r) q (globular b)
    have p := ih (fibre_T a t) h (w t) s r j
    apply Subtype.ext
    rw [← hs,← hr]
    exact cl_eq.mpr (eqv_map ((splitLayer (globular a) 1).inj t) p)
  · intro k
    obtain ⟨s,hs⟩ := k.property
    have hg : Over V u s.val := by
      unfold u t
      rw [pair_nat]
      exact s.property
    obtain ⟨r,hr⟩ := hits (w t) ⟨s.val,hg⟩
    refine ⟨⟨_,⟨r,rfl⟩⟩,Subtype.ext ?_⟩
    exact Eq.trans (cl_eq.mpr (eqv_map ((splitLayer (globular b) 1).inj u) hr)) hs

theorem trunc_equivalence (ih : Reflected.{u} n) (a : T U) (b : T V) {f : Hom U V}
    (w : DK f) : Ordinary.Equivalence (truncMap ih a b f) := by
  refine ⟨map_bijective ih a b f w.2,?_⟩
  intro y
  obtain ⟨x,hx⟩ := w.1 y
  exact ⟨x,(iso_iff ih b _ _).mp (sym hx)⟩

theorem reflect_iso {C D : Ordinary.Category} (F : Ordinary.Fun C D)
    (h : Ordinary.FullyFaithful F) (x y : C.Obj) (e : Ordinary.Iso D (F.obj x) (F.obj y)) :
    Nonempty (Ordinary.Iso C x y) := by
  obtain ⟨f,hf⟩ := (h x y).2 e.to
  obtain ⟨g,hg⟩ := (h y x).2 e.inv
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (h x x).1
    rw [F.mul,F.one,hf,hg,e.unit]
  · apply (h y y).1
    rw [F.mul,F.one,hf,hg,e.counit]

theorem reflected (n : Nat) : Reflected.{u} n := by
  induction n with
  | zero =>
    intro X Y f _ _ w x y e
    exact (w _ _).1 e
  | succ n ih =>
    intro X Y f a b w x y e
    obtain ⟨i⟩ := (iso_iff ih b _ _).mp e
    exact (iso_iff ih a x y).mpr
      (reflect_iso _ (trunc_equivalence ih a b w).1 x y i)

noncomputable def ordinaryTruncation (h : T U) := trunc (reflected n) h
noncomputable def ordinaryMap (a : T U) (b : T V) (f : Hom U V) :=
  truncMap (reflected n) a b f

theorem isomorphic (a : T U) (x y : Obj U) :
    Eqv U x y ↔ Nonempty (Ordinary.Iso (ordinaryTruncation a) x y) :=
  iso_iff (reflected n) a x y

theorem dk_criterion (a : T U) (b : T V) (f : Hom U V) :
    DK f ↔ Ordinary.EssentiallySurjective (ordinaryMap a b f) ∧
      (∀ t : Tuple U 1, DK (fibreNat f t)) := by
  constructor
  · intro h
    exact ⟨(trunc_equivalence (reflected n) a b h).2,h.2⟩
  · rintro ⟨t,h⟩
    refine ⟨?_,h⟩
    intro y
    obtain ⟨x,e⟩ := t y
    exact ⟨x,sym ((isomorphic b _ _).mpr e)⟩

end WeakUnits.Tamsamani.Recursive.Essential
