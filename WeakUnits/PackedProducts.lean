module
public import WeakUnits.ProductContexts

@[expose] public section

/-! # Reading the lower product directly from the two input histories -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

/-- First run the left input next to the initial right cell.
Then run the right input next to the final left cell. -/
def Packed (d : Axis) (y x' : Cell P) (p : Script Z I) (q : Script Z J)
    (s : Script Z (I ⊕ J)) : Prop :=
  ∃ f g : Action Z → Action Z,
    (∀ a ∈ plain p, Mounted d.L y a (f a)) ∧ (∀ a ∈ plain q, Mounted d.R x' a (g a)) ∧
    s = p.map (Prod.map Sum.inl f) ++ q.map (Prod.map Sum.inr g)

theorem mounted_all {l : Steps3 Z} (r : Run3 x l x') (e : w.Fits x y) :
    ∀ a ∈ l, Mounted w y a (w.mount y a) := by
  induction r with
  | nil => simp
  | @cons x z a l t _ ih =>
    subst x
    have b := (Slot.ok_side w a y false).mpr e
    intro i h
    rcases List.mem_cons.mp h with rfl|g
    · exact mounted_iff.mpr ⟨b,rfl⟩
    exact ih (b.side true) _ g

theorem map_mounted {f : Action Z → Action Z}
    (k : ∀ a ∈ plain p, Mounted w y a (f a)) (g : I → K) :
    p.map (Prod.map g f) = w.named y g p := by
  apply List.map_congr_left
  intro z h
  exact Prod.ext rfl (mounted_iff.mp (k z.2 (List.mem_map_of_mem h))).2

theorem packed_iff {s : Script Z (I ⊕ J)} (e : d.Fits x y)
    (r : Run3 x (plain p) x') (t : Run3 y (plain q) y') :
    Packed d y x' p q s ↔ s = d.packed y x' p q := by
  constructor
  · rintro ⟨f,g,a,b,rfl⟩
    rw [map_mounted a,map_mounted b]
    rfl
  rintro rfl
  exact ⟨d.L.mount y,d.R.mount x',mounted_all r e.left,
    mounted_all t (e.replace r.parallel (.refl _)).right,rfl⟩

end WeakUnits.Rewriting.Syntax
