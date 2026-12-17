module
public import WeakUnits.TopColumn

@[expose] public section

/-! # Bases, their slots, and the incidence of active refinement -/
namespace WeakUnits.Cutting
open CutMaps Join Words Interval
variable {C G : Type} {M : Model G C} {K : Book M} {a : C} {B : Thin}

structure Allocation (B : Thin) where
  J : B.Obj → Type
  hit : ∀ {b c}, B.le b c → J b → J c → Prop
  onto : ∀ {b c} (e : B.le b c) j, ∃ i, hit e i j
  disjoint : ∀ {b c} (e : B.le b c) {i k j}, hit e i j → hit e k j → i = k
  self : ∀ b i, hit (B.refl b) i i
  comp : ∀ {b c d} {e : B.le b c} {f : B.le c d} {i j k},
    hit e i j → hit f j k → hit (B.trans e f) i k

namespace Allocation
variable (S : Allocation B) {b c d : B.Obj}

noncomputable def parent (e : B.le b c) (j : S.J c) := (S.onto e j).choose

theorem covers (e : B.le b c) (j : S.J c) : S.hit e (S.parent e j) j :=
  (S.onto e j).choose_spec

theorem above {e : B.le b c} {i j} (h : S.hit e i j) : S.parent e j = i :=
  S.disjoint e (S.covers e j) h

theorem unit (b) (j : S.J b) : S.parent (B.refl b) j = j := S.above (S.self b j)
theorem mul (e : B.le b c) (f : B.le c d) (k : S.J d) :
    S.parent e (S.parent f k) = S.parent (B.trans e f) k :=
  (S.above (S.comp (S.covers e _) (S.covers f k))).symm

end Allocation

/-- The label of a coarse slot and the occurrences it receives from
each finer slot. The functions combine simultaneous top prefixes or
suffixes. -/
structure Assembly (K : Book M) (a : C) (S : Allocation B) where
  cell : ∀ b, S.J b → C
  combine : ∀ b, (S.J b → C) → C
  whole : ∀ b, K.Regions a (cell b) (fun _ => True) (combine b)
  part : ∀ {b c}, B.le b c → S.J b → (S.J c → C) → C
  piece : ∀ {b c} (e : B.le b c) i, K.Regions (cell b i) (cell c) (S.hit e i) (part e i)
  coherent : ∀ {b c} (e : B.le b c) i j (h : S.hit e i j) x,
    (whole c).name j trivial x = (whole b).name i trivial ((piece e i).name j h x)

namespace Assembly
variable {S : Allocation B} (U : Assembly K a S)

noncomputable def slots : Slots (K.E a) B where
  J := S.J
  occ b := (U.whole b).occ
  parent := S.parent
  unit := S.unit
  mul := S.mul
  incl := by
    rintro b c e j _ ⟨_,x,rfl⟩
    exact ⟨trivial,_,(U.coherent e _ j (S.covers e j) x).symm⟩

def frame (b) (i : S.J b) : Frame (K.R (U.cell b i)) (K.R a) ((U.whole b).occ i) :=
  (U.whole b).frame i trivial

abbrev Entries (A : Category C) (b) := ∀ i, Column A (U.cell b i)
abbrev Flags (b) := ∀ i, Levels (K.R a) ((U.whole b).occ i)
noncomputable abbrev Bundle := Family.bundle U.slots (K.R a)

variable {A : Category C} (H : Attached K A) {b c : B.Obj}

noncomputable def flags (p : U.Entries A b) : U.Flags b :=
  fun i => (p i).flag H (U.frame b i)

theorem inj {p q : U.Entries A b} (e : U.flags H p = U.flags H q) : p = q :=
  funext fun i => (Column.unique H (U.frame b i)).mp (congrFun e i)

theorem onto (t : U.Flags b) : ∃ p : U.Entries A b, U.flags H p = t := by
  have k := fun i => Column.onto H (U.frame b i) (t i)
  exact ⟨fun i => (k i).choose,funext fun i => (k i).choose_spec⟩

end Assembly
end WeakUnits.Cutting
