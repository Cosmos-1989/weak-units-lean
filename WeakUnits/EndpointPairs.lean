module
public import WeakUnits.BinaryFactors

@[expose] public section

/-! # Identity factors in dimensions two and three -/
namespace WeakUnits.Rewriting
open Cutting
variable {P : Rules}

theorem ends₂ (P : Rules) : Ends (top2 P) where
  left := by
    rintro x y _ ⟨h,rfl⟩ e
    have t := (Cell.zero_iff x).mp e
    have d : x.src = y.src := by rw [← h]; exact (congrArg Cell.dst t).symm
    rw [t,d,Cell.left]
  right := by
    rintro x y _ ⟨h,rfl⟩ e
    rw [(Cell.zero_iff _).mp e,← h,Cell.right]
  start := by
    rintro x y _ u v ⟨h,rfl⟩ ⟨g,t⟩ e f
    have z : x.src = u.src := (Cell.src_seq h).symm.trans
      ((congrArg Cell.src t.symm).trans (Cell.src_seq g))
    exact ((Cell.zero_iff _).mp e).trans ((congrArg Cell.id z).trans ((Cell.zero_iff _).mp f).symm)
  finish := by
    rintro x y _ u v ⟨h,rfl⟩ ⟨g,t⟩ e f
    have z : y.dst = v.dst := (Cell.dst_seq h).symm.trans
      ((congrArg Cell.dst t.symm).trans (Cell.dst_seq g))
    have r := (Cell.zero_iff _).mp e
    have s := (Cell.zero_iff _).mp f
    have k : y.src = v.src := (congrArg Cell.dst r).symm.trans (z.trans (congrArg Cell.dst s))
    exact r.trans ((congrArg Cell.id k).trans s.symm)

theorem ends₃ (Z : Three P) : Ends (top3 Z) where
  left := by
    rintro x y _ ⟨h,rfl⟩ e
    have t := (Cell3.zero_iff x).mp e
    have d : x.src = y.src := by rw [← h]; exact (congrArg Cell3.dst t).symm
    rw [t,d,Cell3.left]
  right := by
    rintro x y _ ⟨h,rfl⟩ e
    rw [(Cell3.zero_iff _).mp e,← h,Cell3.right]
  start := by
    rintro x y _ u v ⟨h,rfl⟩ ⟨g,t⟩ e f
    have z : x.src = u.src := (Cell3.src_seq h).symm.trans
      ((congrArg Cell3.src t.symm).trans (Cell3.src_seq g))
    exact ((Cell3.zero_iff _).mp e).trans ((congrArg Cell3.id z).trans ((Cell3.zero_iff _).mp f).symm)
  finish := by
    rintro x y _ u v ⟨h,rfl⟩ ⟨g,t⟩ e f
    have z : y.dst = v.dst := (Cell3.dst_seq h).symm.trans
      ((congrArg Cell3.dst t.symm).trans (Cell3.dst_seq g))
    have r := (Cell3.zero_iff _).mp e
    have s := (Cell3.zero_iff _).mp f
    have k : y.src = v.src := (congrArg Cell3.dst r).symm.trans (z.trans (congrArg Cell3.dst s))
    exact r.trans ((congrArg Cell3.id k).trans s.symm)

end WeakUnits.Rewriting
