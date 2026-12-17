module
public import WeakUnits.EventFrame

@[expose] public section

/-! # Classification of the top strings in a prescribed distribution of slots -/
namespace WeakUnits.Cutting
open Join Words Orders
variable {E X : Type} {r : E → E → Prop} {R : X → X → Prop} {P : X → Prop}
  {F : Flags r} {n : Nat}

noncomputable def Frame.scale (f : Frame r R P) (A : Scale F n) : Scale (f.push F) n where
  cut i hi := f.send (A.cut i hi)
  first := by
    rw [A.first]
    funext x
    simp [Frame.send,zero]
  last := by
    rw [A.last]
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Frame.sent,total_iff,and_true,f.range]
  order i j hi hj := f.included.trans (A.order i j hi hj)
  inner p := by
    constructor
    · rintro ⟨q,h,rfl⟩
      obtain ⟨i,t,u,rfl⟩ := (A.inner q).mp h
      exact ⟨_,t,u,rfl⟩
    rintro ⟨i,t,u,rfl⟩
    exact ⟨_,(A.inner _).mpr ⟨_,t,u,rfl⟩,rfl⟩

variable {G C : Type} {M : Model G C} {a : C} {p q : List C}

structure Slot (M : Model G C) (a : C) (R : X → X → Prop) (P : X → Prop) where
  Name : Type
  eq : DecidableEq Name
  data : Events M a Name
  place : Frame data.rel R P

namespace Slot
variable (S : Slot M a R P) (T : Top M) {U V : Levels R P}

def Labels (p : List C) (U : Levels R P) : Prop :=
  let _ := S.eq
  Records T S.data p (S.place.pull U)

theorem realizes (U : Levels R P) : ∃ p, S.Labels T p U :=
  let _ := S.eq
  records T S.data _

theorem available (p : List C) : StringOf T a p ↔ ∃ U, S.Labels T p U := by
  let _ := S.eq
  rw [string_iff T S.data]
  constructor
  · rintro ⟨F,h⟩
    refine ⟨S.place.push F,?_⟩
    unfold Labels
    rw [Frame.pull_push]
    exact h
  rintro ⟨U,h⟩
  exact ⟨_,h⟩

theorem unique (h : S.Labels T p U) (g : S.Labels T q V) : p = q ↔ U = V := by
  let _ := S.eq
  rw [Records.equal T S.data h g]
  exact ⟨fun t => (S.place.push_pull U).symm.trans
    ((congrArg S.place.push t).trans (S.place.push_pull V)),congrArg S.place.pull⟩

theorem refine_iff (h : S.Labels T p U) (g : S.Labels T q V) :
    ((p = [] ∧ q = []) ∨ Finer M a p q) ↔ (∀ t, U.has t → V.has t) := by
  let _ := S.eq
  rw [Records.finer T S.data h g]
  constructor
  · intro d t u
    obtain ⟨w,v,e⟩ := d _ ⟨t,u,rfl⟩
    have k := (S.place.recover w (V.support v)).symm.trans
      ((congrArg S.place.send e).trans (S.place.recover _ (U.support u)))
    exact k ▸ v
  rintro d _ ⟨t,u,rfl⟩
  exact ⟨_,d t u,rfl⟩

theorem scale (h : S.Labels T p U) : Nonempty (Scale U p.length) := by
  let _ := S.eq
  obtain ⟨A⟩ := Records.scale T S.data h
  rw [← S.place.push_pull U]
  exact ⟨S.place.scale A⟩

end Slot

/-- The product over all top strings of one base, including all the
empty strings. -/
structure Layout (M : Model G C) (R : X → X → Prop) (J : Type) (occ : J → X → Prop) where
  arrow : J → C
  slot : ∀ i, Slot M (arrow i) R (occ i)

namespace Layout
variable {J : Type} {occ : J → X → Prop} (L : Layout M R J occ) (T : Top M)

def Objects := {p : J → List C // ∀ i, StringOf T (L.arrow i) (p i)}

noncomputable def encode (p : L.Objects T) (i) : Levels R (occ i) :=
  (((L.slot i).available T _).mp (p.property i)).choose

theorem code (p : L.Objects T) (i) : (L.slot i).Labels T (p.val i) (L.encode T p i) :=
  (((L.slot i).available T _).mp (p.property i)).choose_spec

noncomputable def decode (u : ∀ i, Levels R (occ i)) : L.Objects T :=
  ⟨fun i => ((L.slot i).realizes T (u i)).choose,fun i => ((L.slot i).available T _).mpr
    ⟨_,((L.slot i).realizes T (u i)).choose_spec⟩⟩

theorem encode_decode (u : ∀ i, Levels R (occ i)) : L.encode T (L.decode T u) = u :=
  funext fun i => ((L.slot i).unique T (L.code T _ i)
    ((L.slot i).realizes T (u i)).choose_spec).mp rfl

theorem decode_encode (p : L.Objects T) : L.decode T (L.encode T p) = p :=
  Subtype.ext (funext fun i => ((L.slot i).unique T (L.code T _ i) (L.code T p i)).mpr
    (congrFun (L.encode_decode T _) i))

noncomputable def scale (p : L.Objects T) (i) :
    Scale (L.encode T p i) (p.val i).length :=
  Classical.choice ((L.slot i).scale T (L.code T p i))

end Layout
end WeakUnits.Cutting
