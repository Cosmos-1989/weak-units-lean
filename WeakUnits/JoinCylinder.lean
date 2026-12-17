module
public import WeakUnits.JoinLifting

@[expose] public section

/-!
# Comparing a punctured Grothendieck construction to a categorical join

The objects of A are those remaining in the exceptional fibre. B is
the punctured base. The other fibres each have an initial object.
Transition functors need not preserve those initial objects.

Introduce one ceiling per noninitial base object. The subcategory without
ceilings is the original total category. The subcategory without the old
nonexceptional fibres is the categorical join. Insert ceilings in reverse
order. The lower link of each new ceiling retracts towards its fibre and
then contracts to its initial object. This gives three homotopies of the
star preserving the old part.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)

/-- A functor on a base with one extra initial object, after puncturing
the fibre there. The specified initial objects are only over B. -/
structure Diagram (A B : Thin) where
  F : B.Obj → Thin
  atBase : ∀ b, Map A (F b)
  up : ∀ {b c}, B.le b c → Map (F b) (F c)
  unit : ∀ b x, (up (B.refl b)).app x = x
  mul : ∀ {a b c} (e : B.le a b) (d : B.le b c) x,
    (up d).app ((up e).app x) = (up (B.trans e d)).app x
  comp : ∀ {b c} (d : B.le b c) x, (up d).app ((atBase b).app x) = (atBase c).app x
  zero : ∀ b, (F b).Obj
  least : ∀ b x, (F b).le (zero b) x

namespace Diagram
variable {A B : Thin} (D : Diagram A B)

inductive Pt where
  | root (x : A.Obj)
  | slot (b : B.Obj) (x : (D.F b).Obj)
  | cap (b : B.Obj)

open Pt

def related : D.Pt → D.Pt → Prop
  | root a,root a' => A.le a a'
  | root a,slot b y => (D.F b).le ((D.atBase b).app a) y
  | root _,cap _ => True
  | slot a x,slot b y => ∃ d : B.le a b, (D.F b).le ((D.up d).app x) y
  | slot a _,cap b => B.le a b
  | cap a,cap b => B.le a b
  | _,_ => False

theorem refl (p : D.Pt) : D.related p p := by
  cases p with
  | root => exact A.refl _
  | cap => exact B.refl _
  | slot b x => exact ⟨B.refl _, by rw [D.unit]; exact (D.F b).refl _⟩

theorem trans {u v w : D.Pt} (h : D.related u v) (k : D.related v w) : D.related u w := by
  cases u <;> cases v <;> cases w <;> simp only [related] at h k ⊢ <;>
    try contradiction
  all_goals try trivial
  · exact A.trans h k
  · exact Thin.trans _ (Map.mono _ h) k
  · obtain ⟨d,e⟩ := k
    have p := (D.up d).mono h
    rw [D.comp] at p
    exact Thin.trans _ p e
  · obtain ⟨d,e⟩ := h
    obtain ⟨f,g⟩ := k
    have p := (D.up f).mono e
    rw [D.mul] at p
    exact ⟨B.trans d f, Thin.trans _ p g⟩
  · exact B.trans h.choose k
  · exact B.trans h k
  · exact B.trans h k

def cylinder : Thin := ⟨D.Pt,D.related,D.refl,D.trans⟩

/-- A stage where precisely the ceilings indexed by S have been inserted. -/
def old (S : B.Obj → Prop) : D.cylinder.Obj → Prop
  | cap b => S b
  | _ => True

/-- The total category after removing the initial pair. -/
def groth := sub D.cylinder (D.old (fun _ => False))

/-- The star of a fresh ceiling after all greater ceilings and no
smaller ceilings have been inserted. -/
def star (S : B.Obj → Prop) (b : B.Obj) : D.cylinder.Obj → Prop
  | root _ => True
  | slot c _ => B.le c b
  | cap c => B.le b c ∧ (c = b ∨ S c)

def localPos (S : B.Obj → Prop) (b : B.Obj) := sub D.cylinder (D.star S b)

variable (S : B.Obj → Prop) (b : B.Obj)

def keep (p : (D.localPos S b).Obj) := D.old S p.val

def risePt : (D.localPos S b).Obj → (D.localPos S b).Obj
  | ⟨root a,_⟩ => ⟨slot b ((D.atBase b).app a),B.refl _⟩
  | ⟨slot _ x,h⟩ => ⟨slot b ((D.up h).app x),B.refl _⟩
  | ⟨cap c,h⟩ => ⟨cap c,h⟩

theorem self {x y : (D.F b).Obj} (h : (D.F b).le x y) : D.related (slot b x) (slot b y) :=
  ⟨B.refl _,by rw [D.unit]; exact h⟩

def rise : Map (D.localPos S b) (D.localPos S b) where
  app := D.risePt S b
  mono := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    change D.related x y at h
    cases x <;> cases y <;> simp only [related] at h <;> try contradiction
    · exact D.self b ((D.atBase b).mono h)
    · apply D.self
      have h' := (D.up (show B.le _ b from hy)).mono h
      rw [D.comp] at h'
      exact h'
    · exact hy.1
    · apply D.self
      obtain ⟨e,q⟩ := h
      have k := (D.up (show B.le _ b from hy)).mono q
      rw [D.mul] at k
      exact k
    · exact hy.1
    · exact h

theorem rising : Below (identity (D.localPos S b)) (D.rise S b) := by
  rintro ⟨x,h⟩
  cases x with
  | root => exact (D.F b).refl _
  | slot => exact ⟨h,(D.F b).refl _⟩
  | cap => exact B.refl _

theorem keep_rise : Closed (D.keep S b) (D.rise S b) := by
  rintro ⟨x,h⟩ p
  cases x <;> first | exact p | exact True.intro

/-- Map the old lower link to the bottom of the fibre. -/
def floorPt : (D.localPos S b).Obj → (D.localPos S b).Obj
  | ⟨cap c,h⟩ => ⟨cap c,h⟩
  | _ => ⟨slot b (D.zero b),B.refl _⟩

def floorMap : Map (D.localPos S b) (D.localPos S b) where
  app := D.floorPt S b
  mono := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    change D.related x y at h
    cases x <;> cases y <;> simp only [related] at h <;> try contradiction
    all_goals first | exact D.refl (slot b (D.zero b)) | exact hy.1 | exact h

theorem floor_rise : Below (D.floorMap S b) (D.rise S b) := by
  rintro ⟨x,h⟩
  cases x <;> first | exact D.self b (D.least b _) | exact B.refl _

theorem keep_floor : Closed (D.keep S b) (D.floorMap S b) := by
  rintro ⟨x,h⟩ p
  cases x <;> first | exact p | exact True.intro

open Classical in
/-- Move the new ceiling itself to the bottom as well. -/
noncomputable def dropPt : (D.localPos S b).Obj → (D.localPos S b).Obj
  | ⟨cap c,h⟩ => if S c then ⟨cap c,h⟩ else ⟨slot b (D.zero b),B.refl _⟩
  | _ => ⟨slot b (D.zero b),B.refl _⟩

theorem drop_yes {c} (h : D.star S b (cap c)) (e : S c) :
    D.dropPt S b ⟨cap c,h⟩ = ⟨cap c,h⟩ := by
  classical
  exact ite_eq_left (t := (⟨cap c,h⟩ : (D.localPos S b).Obj)) (e := ⟨slot b (D.zero b),B.refl _⟩) e

theorem drop_no {c} (h : D.star S b (cap c)) (e : ¬ S c) :
    D.dropPt S b ⟨cap c,h⟩ = ⟨slot b (D.zero b),B.refl _⟩ := by
  classical
  exact ite_eq_right (t := (⟨cap c,h⟩ : (D.localPos S b).Obj)) (e := ⟨slot b (D.zero b),B.refl _⟩) e

variable (noneBelow : ∀ c, S c → ¬ B.le c b)

include noneBelow in
theorem drop_mono {p q : (D.localPos S b).Obj} (e : (D.localPos S b).le p q) :
    (D.localPos S b).le (D.dropPt S b p) (D.dropPt S b q) := by
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy⟩ := q
  change D.related x y at e
  cases x <;> cases y <;> simp only [related] at e <;> try contradiction
  · exact D.refl (slot b (D.zero b))
  · exact D.refl (slot b (D.zero b))
  · rename_i c
    by_cases a : S c
    · rw [D.drop_yes S b hy a]; exact hy.1
    · rw [D.drop_no S b hy a]; exact D.refl (slot b (D.zero b))
  · exact D.refl (slot b (D.zero b))
  · rename_i c
    by_cases a : S c
    · rw [D.drop_yes S b hy a]; exact hy.1
    · rw [D.drop_no S b hy a]; exact D.refl (slot b (D.zero b))
  · rename_i c d
    by_cases a : S c
    · have v : S d := Classical.byContradiction fun k =>
        noneBelow _ a ((hy.2.resolve_right k) ▸ e)
      rw [D.drop_yes S b hx a,D.drop_yes S b hy v]
      exact e
    · rw [D.drop_no S b hx a]
      by_cases v : S d
      · rw [D.drop_yes S b hy v]; exact hy.1
      · rw [D.drop_no S b hy v]; exact D.refl (slot b (D.zero b))

noncomputable def down (law : ∀ c, S c → ¬ B.le c b) : Map (D.localPos S b) (D.localPos S b) :=
  ⟨D.dropPt S b,D.drop_mono S b law⟩

include noneBelow in
theorem down_floor : Below (D.down S b noneBelow) (D.floorMap S b) := by
  rintro ⟨x,h⟩
  cases x
  · exact D.refl (slot b (D.zero b))
  · exact D.refl (slot b (D.zero b))
  · rename_i c
    change (D.localPos S b).le (D.dropPt S b ⟨cap c,h⟩) _
    by_cases e : S c
    · rw [D.drop_yes S b h e]; exact B.refl _
    · rw [D.drop_no S b h e]; exact h.1

include noneBelow in
theorem lands (p) : D.keep S b ((D.down S b noneBelow).app p) := by
  obtain ⟨x,h⟩ := p
  cases x
  · exact True.intro
  · exact True.intro
  · rename_i c
    change D.keep S b (D.dropPt S b ⟨cap c,h⟩)
    by_cases e : S c
    · rw [D.drop_yes S b h e]; exact e
    · rw [D.drop_no S b h e]; exact True.intro

end Diagram
end WeakUnits.Join
