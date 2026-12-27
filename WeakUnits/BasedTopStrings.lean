module
public import WeakUnits.BasedSquares
public import WeakUnits.TopOrder

@[expose] public section

/-! # Lifting nonidentity factorizations to a fixed pair of objects -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y : C.graph.Obj} {I : Type}

/-- Nonempty lists of nonidentity factors for actual top composition.
The matching equation is imposed in the based hom. -/
inductive TopString (C : Computad Z) {x y : C.graph.Obj} :
    List (C.Top x y) → C.Top x y → Prop
  | one {a} : a ≠ C.id₃ (C.src a) → TopString C [a] a
  | more {a b l} (e : C.dst a = C.src b) :
      a ≠ C.id₃ (C.src a) → TopString C l b → TopString C (a::l) (C.sequence a b e)

def strip (l : List (C.Top x y)) : List (Cell3 Z) := l.map Subtype.val

theorem strip_inj : Function.Injective (strip (C := C) (x := x) (y := y)) := by
  intro l
  induction l with
  | nil =>
    intro k e
    cases k with
    | nil => rfl
    | cons b k => contradiction
  | cons a l ih =>
    intro k e
    cases k with
    | nil => contradiction
    | cons b k =>
      obtain ⟨r,s⟩ := List.cons.inj e
      have t : a = b := Subtype.ext r
      rw [t,ih s]

theorem genuine (a : C.Top x y) : a ≠ C.id₃ (C.src a) ↔ 0 < a.val.count := by
  rw [Nat.pos_iff_ne_zero]
  simp only [ne_eq,Cell3.zero_iff]
  exact not_congr ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

open Words
theorem TopString.product {a : C.Top x y} {l} (h : C.TopString l a) :
    Product (top3 Z) (strip l) a.val := by
  induction h with
  | one m => exact .one ((genuine _).mp m)
  | more e m _ ih =>
    exact .more ((genuine _).mp m) ih ⟨congrArg Subtype.val e,rfl⟩

theorem lift_product {a : Cell3 Z} {l} (h : Product (top3 Z) l a)
    (v : C.graph.Walk x a.src.src y) :
    ∃ p : List (C.Top x y), strip p = l ∧ C.TopString p ⟨a,v⟩ := by
  induction h with
  | @one b m => exact ⟨[⟨b,v⟩],rfl,.one ((genuine _).mpr m)⟩
  | @more b c a l m _ k ih =>
    obtain ⟨e,rfl⟩ := (show b.dst = c.src ∧ b.seq c = a from k)
    obtain ⟨u,w⟩ := (C.top_factors e).mp v
    obtain ⟨p,rfl,r⟩ := ih w
    exact ⟨⟨b,u⟩::p,rfl,TopString.more (C := C) (a := ⟨b,u⟩) (b := ⟨c,w⟩) (Subtype.ext e)
      ((genuine _).mpr m) r⟩

theorem string_iff (a : C.Top x y) (l) :
    C.TopString l a ↔ Product (top3 Z) (strip l) a.val := by
  refine ⟨TopString.product,fun h => ?_⟩
  obtain ⟨p,t,m⟩ := lift_product (C := C) h a.property
  exact strip_inj t ▸ m

end WeakUnits.Rewriting.Computad
