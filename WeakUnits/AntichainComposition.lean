module
public import WeakUnits.AntichainBijection

@[expose] public section

/-! # Expansion is compatible with the horizontal and vertical products -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

variable {z t u : Cell Z.enlarged}

theorem raise_fits (e : d.Fits z t) : d.Fits (raiseArrow z).val.src (raiseArrow t).val.src := by
  rw [raise_src,raise_src]
  cases d
  · exact trivial
  change ((Z.side false).plug.act z).dst = ((Z.side false).plug.act t).src
  rw [Fill.dst_act,Fill.src_act]
  exact e

theorem expanded_product [DecidableEq I] [DecidableEq J] (l : Reads z x p) (k : Reads t y q)
    (e : Composes d z t u) (r : Executes x p x') :
    ∃ v s, Composes d x y v ∧ Packed d y x' p q s ∧ Reads u v s := by
  obtain ⟨rfl,g⟩ := reads_expansion_iff.mp l
  obtain ⟨rfl,j⟩ := reads_expansion_iff.mp k
  obtain ⟨h,rfl⟩ := composes_iff.mp e
  have a := raise_fits h
  have b : (raiseArrow z).val.dst = x' := g.runs.dst_eq (executes_iff.mp r)
  subst x'
  refine ⟨_,_,composes_iff.mpr ⟨a,rfl⟩,(packed_iff a g.runs j.runs).mpr rfl,?_⟩
  rw [reads_expansion_iff,raise_prod h,Axis.src_lower a]
  exact ⟨rfl,g.product j a⟩

end WeakUnits.Rewriting.Syntax
