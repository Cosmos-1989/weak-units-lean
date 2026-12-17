module
public import WeakUnits.EnrichedFull

@[expose] public section

/-! # Pairs of strict nerves with a condition on the two labels -/
namespace WeakUnits.Theta.Site
variable {C : Cat} {K L M : SetPre C} {S : Support C} {x y z : C.Obj}

theorem UniqueOn.separated {U : Part (yo (C := C) x)} (h : UniqueOn K U (full _))
    {a b : K.obj x} (e : ∀ {y} (f : C.hom y x), U.has f → K.res f a = K.res f b) : a = b := by
  have t := h.one (yoneda K a).label (yoneda K b).label (Label.ext e)
  exact (K.ident a).symm.trans ((Label.at_eq t (C.unit x) trivial).trans (K.ident b))

structure PairCondition (K L : SetPre C) where
  valid : ∀ {x}, K.obj x → L.obj x → Prop
  res : ∀ {x y} (f : C.hom x y) a b, valid a b → valid (K.res f a) (L.res f b)

namespace PairCondition
variable (R : PairCondition K L)

def family : SetPre C where
  obj x := {p : K.obj x × L.obj x // R.valid p.1 p.2}
  res f p := ⟨(K.res f p.1.1,L.res f p.1.2),R.res f _ _ p.2⟩
  ident _ := Subtype.ext (Prod.ext (K.ident _) (L.ident _))
  comp _ _ _ := Subtype.ext (Prod.ext (K.comp _ _ _) (L.comp _ _ _))

def fst : NatMap R.family K := ⟨fun p => p.val.1,fun _ _ => rfl⟩
def snd : NatMap R.family L := ⟨fun p => p.val.2,fun _ _ => rfl⟩

def Local (S : Support C) : Prop := ∀ {x} (a : K.obj x) (b : L.obj x),
  (∀ {y} (f : C.hom y x), (S.core x).has f → R.valid (K.res f a) (L.res f b)) → R.valid a b

theorem strict (k : StrictSegal S K) (l : StrictSegal S L) (h : R.Local S) :
    StrictSegal S R.family := by
  intro x
  apply bij_unique
  · intro p q e
    exact Subtype.ext (Prod.ext ((k x).separated fun f g =>
      congrArg R.fst.app (Label.at_eq e f g))
      ((l x).separated fun f g => congrArg R.snd.app (Label.at_eq e f g)))
  intro t
  obtain ⟨p,hp⟩ := (k x).onto (t.post R.fst)
  obtain ⟨q,hq⟩ := (l x).onto (t.post R.snd)
  have left {y} (f : C.hom y x) g : K.res f p.point = (t.val f g).val.1 :=
    (p.repr f).trans (Label.at_eq hp _ _)
  have right {y} (f : C.hom y x) g : L.res f q.point = (t.val f g).val.2 :=
    (q.repr f).trans (Label.at_eq hq _ _)
  refine ⟨⟨(p.point,q.point),h _ _ ?_⟩,Label.ext (fun f g =>
    Subtype.ext (Prod.ext (left f g) (right f g)))⟩
  intro y f g
  rw [left f g,right f g]
  exact (t.val f g).property

theorem local_of_reflect (c : Strings.ConstantOn S)
    (h : ∀ {x y} (f : C.hom y x) a b, R.valid (K.res f a) (L.res f b) → R.valid a b) :
    R.Local S := by
  intro x a b g
  obtain ⟨_,f,t⟩ := Strings.core_point c x
  exact h f a b (g f t)

def fibreProduct (f : NatMap K M) (g : NatMap L M) : PairCondition K L where
  valid a b := f.app a = g.app b
  res u _ _ h := (f.natural u _).trans ((congrArg (M.res u) h).trans (g.natural u _).symm)

theorem strict_fibreProduct (k : StrictSegal S K) (l : StrictSegal S L) (m : StrictSegal S M)
    (f : NatMap K M) (g : NatMap L M) : StrictSegal S (fibreProduct f g).family := by
  apply strict _ k l
  intro x a b h
  exact (m x).separated fun u t => (f.natural u a).symm.trans ((h u t).trans (g.natural u b))

end PairCondition
end WeakUnits.Theta.Site
