module
public import WeakUnits.PartialGluing

@[expose] public section

/-! # Relative path lifting from the vertical Kan test -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track

abbrev slab (K : Simp) := times K (simplex 1)

def line (U : Sub K) : Sub (slab K) where
  has t := U.has t.1
  stable u _ h := U.stable u h

def endAt (U : Sub K) (i : Fin 2) : Sub (slab K) where
  has t := U.has t.1 ∧ t.2 = const i _
  stable := by
    rintro m n u ⟨x,v⟩ ⟨h,w⟩
    change v = _ at w
    subst v
    exact ⟨U.stable u h,rfl⟩

def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩

def cylinder (p : PartialMap U X) : PartialMap (line U) X :=
  ⟨fun t h => p.val t.1 h,fun u t h => p.natural u t.1 h⟩

def edge (p : PartialMap U X) (i : Fin 2) : PartialMap (endAt U i) X :=
  ⟨fun t h => p.val t.1 h.1,fun u t h => p.natural u t.1 h.1⟩

theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h

theorem base (u : Below U V) : Below ((line U).union (endAt V 0)) (line V) :=
  fun t h => h.elim (u t.1) And.left

def slide (U V : Sub K) :
    Vertical.Slide (inside ((line U).union (endAt V 0)) (line V)) where
  run t s := ⟨(t.val.1,Cylinder.meet t.val.2 (Arrow.time s)),t.property⟩
  nat _ _ _ := rfl
  land t := .inr ⟨t.property,Cylinder.meet_zero _⟩
  stay := by
    intro n t s h
    rcases h with h|⟨h,e⟩
    · exact .inl h
    exact .inr ⟨h,(congrArg (fun u => Cylinder.meet u (Arrow.time s)) e).trans
      (Cylinder.zero_meet _)⟩
  finish t := Subtype.ext (Prod.ext rfl (Cylinder.meet_one _))

theorem extend (k : KanObject X) (u : Below U V) (a : PartialMap (line U) X) (b : PartialMap V X)
    (h : along a 0 = b.restr u) :
    ∃ r : PartialMap (line V) X, r.restr (mono u) = a ∧ along r 0 = b := by
  have e : a.EqualOn (edge b 0) := by
    rintro n ⟨x,t⟩ l ⟨v,w⟩
    change t = const 0 n at w
    subst t
    exact val_eq h _ l
  obtain ⟨r,m⟩ := k (base u) (slide U V).anodyne (a.glue (edge b 0) e)
  exact ⟨r,PartialMap.ext fun t g => (val_eq m t (.inl g)).trans (a.first _ e t g),
    PartialMap.ext fun x g => (val_eq m (x,const 0 _) (.inr ⟨g,rfl⟩)).trans
      (a.second _ e _ ⟨g,rfl⟩)⟩

end Track
end WeakUnits.Pasting
