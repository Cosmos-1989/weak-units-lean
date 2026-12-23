module
public import WeakUnits.PureStringTerminal

@[expose] public section

/-! # Relative comparison on the pure nerve of the free nonunital category on a graph -/
namespace WeakUnits.Rewriting.Incidence
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term Interval
noncomputable section
variable {E : Type} (G : Incidence E)

namespace Pure

abbrev nerve := G.length.pureNerve
abbrev Word := Term.Cell (nerve G)
abbrev generators (w : Word G) := G.length.weight w ≤ 1

def letter (i : E) : Word G :=
  ⟨G.letter₁ i,fun x => by
    obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change ¬ G.paths.Idle (G.letter₁ i).total
    rw [G.letter₁_val]
    exact G.length.pos (show 0 < G.length.rank (Arrow.edge G i) from Nat.zero_lt_succ _)⟩

theorem generator_iff (w : Word G) : generators G w ↔ ∃ i, w = letter G i := by
  have l := G.length.ne (Length.nonempty (L := G.length) w)
  constructor
  · intro h
    change w.val.total.word.length ≤ 1 at h
    change 0 < w.val.total.word.length at l
    cases a : w.val.total.word with
    | nil => rw [a] at l; contradiction
    | cons i t =>
      rw [a,List.length_cons] at h
      have p : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst t
      exact ⟨i,Subtype.ext (Chain.single_ext
        ((Arrow.nonempty_ext (p := w.val.total) (q := Arrow.edge G i)
          (by rw [a]; simp) a).trans (G.letter₁_val i).symm))⟩
  rintro ⟨i,rfl⟩
  change G.length.rank (G.letter₁ i).total ≤ 1
  rw [G.letter₁_val]
  exact Nat.le_refl _

theorem terminal (w : Word G) (k : ¬ generators G w) :
    Nonempty (Bar.Contracts (Term.presentations w)) := by
  apply Length.contracts G.rigid G.nested
  intro h
  obtain ⟨i,a⟩ := atom_edge h (Length.nonempty w)
  exact k ((generator_iff G w).mpr ⟨i,Subtype.ext (Chain.single_ext
    (a.trans (G.letter₁_val i).symm))⟩)

variable {G} {Y : Pre (siteCat 1)}
    {D : Word G → Prop} (d : Term.Closed D) (i : ∀ ⦃w⦄, generators G w → D w)

def family : Range (nerve G) := Range.ofRank Length.short.closed d i G.length.wordRank

theorem relative (c : SegalFibrant (system 1) Y)
    (e : Fin 2 → (space (sections d) Y).obj 0) :
    (family d i).Relative e :=
  (family d i).contractible_presentations e c (fun w => terminal G w.val w.property.2)

end Pure
end
end WeakUnits.Rewriting.Incidence
