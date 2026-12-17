module
public import WeakUnits.IdleHistory

@[expose] public section

/-! # Horizontal and vertical products of three-arrows -/
namespace WeakUnits.Rewriting
open Cube Marked
variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}
    {x x' y y' : Cell P} {l k : Steps3 Z}

namespace Axis

theorem Fits.left (h : d.Fits x y) : d.L.Fits x y := h
theorem Fits.right (h : d.Fits x y) : d.R.Fits y x := h

noncomputable def steps (d : Axis) (y x' : Cell P) (l k : Steps3 Z) :=
  d.L.carry y l ++ d.R.carry x' k

theorem Fits.run (h : d.Fits x y) (r : Run3 x l x') (s : Run3 y k y') :
    Run3 (d.prod x y) (d.steps y x' l k) (d.prod x' y') :=
  (h.left.run r).append ((h.replace r.parallel (.refl _)).right.run s)

noncomputable def packed (d : Axis) (y x' : Cell P) (s : Script Z I) (t : Script Z J) :=
  d.L.named y Sum.inl s ++ d.R.named x' Sum.inr t

@[simp] theorem plain_packed (d : Axis) (y x' : Cell P) (s : Script Z I) (t : Script Z J) :
    plain (d.packed y x' s t) = d.steps y x' (plain s) (plain t) := by
  simp [packed,steps]

@[simp] theorem labels_packed (d : Axis) (y x' : Cell P) (s : Script Z I) (t : Script Z J) :
    labels (d.packed y x' s t) = sumList (labels s) (labels t) := by simp [packed,sumList]

theorem Fits.packed {s u : Script Z I} {t v : Script Z J}
    (h : d.Fits x y) (r : Run3 x (plain s) x') (z : Run3 y (plain t) y')
    (m : Reach s u) (n : Reach t v) : Reach (d.packed y x' s t) (d.packed y x' u v) :=
  (h.left.reach _ r m).append ((h.replace r.parallel (.refl _)).right.reach _ z n)

noncomputable def path3 (d : Axis) (p q : Path3 Z) (h : d.Fits p.src q.src) : Path3 Z :=
  ⟨_,_,_,h.run p.runs q.runs⟩

theorem agree_path3 {p q r s : Path3 Z} (u : p.agree r) (v : q.agree s)
    (h : d.Fits p.src q.src) (k : d.Fits r.src s.src) :
    (d.path3 p q h).agree (d.path3 r s k) := by
  have a := Path3.end_eq u
  have b := v.1
  constructor
  · change d.prod p.src q.src = d.prod r.src s.src
    rw [u.1,v.1]
  change Exchange3 (d.steps q.src p.dst p.steps q.steps) (d.steps s.src r.dst r.steps s.steps)
  rw [← b,← a]
  exact (h.left.exchange p.runs u.2).append ((h.replace p.runs.parallel (.refl _)).right.exchange
    q.runs v.2)

/-- The laws are stated on matching pairs. -/
noncomputable def lower (d : Axis) : Cell3 Z → Cell3 Z → Cell3 Z := by
  classical
  refine Quotient.lift₂
    (fun p q : Path3 Z => if h : d.Fits p.src q.src then Cell3.ofPath (d.path3 p q h)
      else Cell3.ofPath p) ?_
  intro p q r s u v
  have b : d.Fits p.src q.src ↔ d.Fits r.src s.src := by rw [u.1,v.1]
  split <;> split
  · exact Cell3.eq.mpr (agree_path3 u v _ _)
  · exact False.elim (by rename_i h k; exact k (b.mp h))
  · exact False.elim (by rename_i h k; exact h (b.mpr k))
  exact Cell3.eq.mpr u

theorem lower_mk (d : Axis) (p q : Path3 Z) (h : d.Fits p.src q.src) :
    d.lower (Cell3.ofPath p) (Cell3.ofPath q) = Cell3.ofPath (d.path3 p q h) := by
  classical
  unfold lower Cell3.ofPath
  exact dite_eq_left h

variable {a b : Cell3 Z}

theorem src_lower (h : d.Fits a.src b.src) : (d.lower a b).src = d.prod a.src b.src := by
  obtain ⟨p,rfl⟩ := a.rep
  obtain ⟨q,rfl⟩ := b.rep
  rw [d.lower_mk p q h]; rfl

theorem dst_lower (h : d.Fits a.src b.src) : (d.lower a b).dst = d.prod a.dst b.dst := by
  obtain ⟨p,rfl⟩ := a.rep
  obtain ⟨q,rfl⟩ := b.rep
  rw [d.lower_mk p q h]; rfl

theorem count_lower (h : d.Fits a.src b.src) : (d.lower a b).count = a.count + b.count := by
  obtain ⟨p,rfl⟩ := a.rep
  obtain ⟨q,rfl⟩ := b.rep
  rw [d.lower_mk p q h]
  simp [path3,steps,Slot.carry]

theorem lower_id (Z : Three P) (h : d.Fits x y) :
    d.lower (Cell3.id (Z := Z) x) (Cell3.id y) = Cell3.id (d.prod x y) := by
  rw [Cell3.id,Cell3.id,lower_mk _ _ _ h]; rfl

end Axis
end WeakUnits.Rewriting
