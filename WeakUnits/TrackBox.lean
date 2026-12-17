module
public import WeakUnits.TrackLifting

@[expose] public section

/-! # The relative two-ended cylinder for a vertical trivial inclusion -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track

def perimeter (U V : Sub K) :=
  (line U).union ((endAt V 0).union (endAt V 1))

theorem frame (u : Below U V) : Below (perimeter U V) (line V) :=
  fun t v => v.elim (u t.1) (fun z => z.elim And.left And.left)

def ends : Sub (simplex 1) where
  has t := t = const 0 _ ∨ t = const 1 _
  stable := by rintro m n u t (rfl|rfl); exact .inl rfl; exact .inr rfl

theorem anodyne (h : Vertical.Anodyne (inside U V)) :
    Vertical.Anodyne (inside (perimeter U V) (line V)) := by
  intro T Z W k p
  let d := Vertical.box ends.asPart W
  let pair {n} (t : V.space.obj n) (v : (Vertical.product (simplex 1).asSpace Z).obj n) :
      (Vertical.product (line V).space Z).obj n := (⟨(t.val,v.1),t.property⟩,v.2)
  have convert {n} (t : V.space.obj n) (v : (Vertical.product (simplex 1).asSpace Z).obj n)
      (b : (Vertical.box (inside U V) d).holds (t,v)) :
      (Vertical.box (inside (perimeter U V) (line V)) W).holds (pair t v) := by
    rcases b with g|((g|g)|g)
    · exact .inl (.inl g)
    · exact .inl (.inr (.inl ⟨t.property,g⟩))
    · exact .inl (.inr (.inr ⟨t.property,g⟩))
    exact .inr g
  let old : Vertical.Partial (Vertical.box (inside U V) d) T :=
    ⟨fun t b => p.val _ (convert t.1 t.2 b),fun u t b => p.nat u _ (convert t.1 t.2 b)⟩
  obtain ⟨l,m,g⟩ := h k old
  refine ⟨fun t => l (⟨t.1.val.1,t.1.property⟩,t.1.val.2,t.2),
    fun u t => m u (⟨t.1.val.1,t.1.property⟩,t.1.val.2,t.2),?_⟩
  intro n t b
  have c : (Vertical.box (inside U V) d).holds (⟨t.1.val.1,t.1.property⟩,t.1.val.2,t.2) := by
    rcases b with (b|(b|b))|b
    · exact .inl b
    · exact .inr (.inl (.inl b.2))
    · exact .inr (.inl (.inr b.2))
    exact .inr (.inr b)
  exact g _ c

end Track
end WeakUnits.Pasting
