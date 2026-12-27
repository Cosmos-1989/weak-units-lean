module
public import WeakUnits.ObjectPairs

@[expose] public section

/-! # A natural strict span through dimension three with an edge on the entire lower nerve -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison

section
open Cells.Native.Levels View CellLevel
variable {R : Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type}
    {M : StrictAction (J := J) (fun a => onObjectsOnly (O a))} {P : Span B M}
namespace Stage₁
variable (h : LowerPath at₁ P R.at₁)

structure Solution (h : LowerPath at₁ P R.at₁) where
  w : (maps (height₁.source (action h)) R.at₁).obj 1
  ends : ∀ j, atEnd w j = (span h).ends₁ j
  lower : ∀ a {x : Augmented.Shape (region 0)} (s : ((height₀.source M).obj a).obj (some x)),
    (w.val a).app (inc₀ (category h a) s) = (h.path.val a).app s
  generator : ∀ a (s : h.Triple a), (w.val a).app (gen h s) = s.2.edge

def solve (H : Common R)
    (l : ∀ j, h.label j = (B.labelled j).stage₁) : Solution h :=
  let u := extend h H l
  ⟨u.choose,u.choose_spec.1,u.choose_spec.2.1,u.choose_spec.2.2⟩

abbrev Solution.next {h : LowerPath at₁ P R.at₁} (s : Solution h) :=
  (span h).next₂ s.w s.ends

end Stage₁
end

section
open Cells.Native.Levels View CellLevel
variable {R : Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {M : StrictAction (J := J) (fun a => free₁ (E a))} {P : Span B M}
namespace Stage₂
variable (h : LowerPath at₂ P R.at₂)

structure Solution (h : LowerPath at₂ P R.at₂) where
  w : (maps (height₂.source (action h)) R.at₂).obj 1
  ends : ∀ j, atEnd w j = (span h).ends₂ j
  lower : ∀ a {x : Augmented.Shape (region 1)} (s : ((height₁.source M).obj a).obj (some x)),
    (w.val a).app (inc₁ (category h a) s) = (h.path.val a).app s
  generator : ∀ a (s : h.Triple a), (w.val a).app (gen h s) = s.2.edge

def solve (H : Common R) (c : ∀ j, (B.labelled j).Covers)
    (l : ∀ j, h.label j = (B.labelled j).stage₂) : Solution h :=
  let u := extend h H c l
  ⟨u.choose,u.choose_spec.1,u.choose_spec.2.1,u.choose_spec.2.2⟩

abbrev Solution.next {h : LowerPath at₂ P R.at₂} (s : Solution h) :=
  (span h).next₃ s.w s.ends

end Stage₂
end

section
open Cells.Native.Levels View CellLevel
variable {R : Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {M : StrictAction (J := J) (fun a => free₂ (G a))} {P : Span B M}
namespace Stage₃
variable (h : LowerPath at₃ P R.at₃)

structure Solution (h : LowerPath at₃ P R.at₃) where
  w : (maps (height₃.source (action h)) R.at₃).obj 1
  ends : ∀ j, atEnd w j = (span h).ends₃ j
  lower : ∀ a {x : Augmented.Shape (region 2)} (s : ((height₂.source M).obj a).obj (some x)),
    (w.val a).app (inc₂ (category h a) s) = (h.path.val a).app s
  generator : ∀ a (s : h.Triple a), (w.val a).app (gen h s) = s.2.edge

def solve (H : Common R)
    (l : ∀ j, h.label j = (B.labelled j).stage₃) : Solution h :=
  let u := extend h H l
  ⟨u.choose,u.choose_spec.1,u.choose_spec.2.1,u.choose_spec.2.2⟩

abbrev Solution.next {h : LowerPath at₃ P R.at₃} (s : Solution h) :=
  (span h).next₄ s.w s.ends

end Stage₃
end

variable {R : Target J (siteCat 4)}

structure PairedTower (B : Sides R) where
  first : Stage₁.Solution (Stage₀.next B)
  second : Stage₂.Solution first.next
  third : Stage₃.Solution second.next

namespace PairedTower
open View CellLevel
variable (B : Sides R)

/-- All triples are used in each dimension, with one simultaneous
    extension after adjoining each family of generators. -/
def build (H : Common R) (c : ∀ j, (B.labelled j).Covers) : PairedTower B :=
  let r := Stage₁.solve (Stage₀.next B) H (fun _ => rfl)
  let s := Stage₂.solve r.next H c (fun _ => rfl)
  ⟨r,s,Stage₃.solve s.next H (fun _ => rfl)⟩

variable {B} (p : PairedTower B)
abbrev obj := Stage₃.category p.second.next
abbrev action : StrictAction p.obj := Stage₃.action p.second.next
abbrev span : Span B p.action := Stage₃.span p.second.next
abbrev comparison : LowerPath at₄ p.span R := p.third.next

theorem natural_comparison :
    ∃ w : (maps (height₃.source p.action) R.at₃).obj 1,
      ∀ j, atEnd w j = p.span.ends₃ j := ⟨p.third.w,p.third.ends⟩

end PairedTower

end
end WeakUnits.Theta.Indexed
