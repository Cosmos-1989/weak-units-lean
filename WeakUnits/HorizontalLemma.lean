module
public import WeakUnits.PortConnectivity

@[expose] public section

/-! # The horizontal and small-word lemmas for the actual free two-dimensional nerve -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
variable {p : Alphabet.Word (FreeSource.two G)}

open Ports Wiring.Address

abbrev diagram (D : Widths U) (p : Alphabet.Word (FreeSource.two G)) :=
  Connected D (label D (readDisk p))

namespace Picture

theorem read_actual_inv (p : Alphabet.Word (FreeSource.two G)) :
    Bar.seq (ofActual p) (toActual p) = Bar.ident (presentations p) := by
  apply Bar.fun_ext (fun v => Subst.Lifts.actual_read v)
  rintro ⟨(_|a),ha,_⟩ ⟨(_|b),hb,_⟩ f
  all_goals first | exact (ha trivial).elim | exact (hb trivial).elim | rfl

theorem actual_read_inv (h : Seamless (readDisk p)) :
    Bar.seq (toActual p) (ofActual p) = Bar.ident (category p) := by
  apply Bar.fun_ext (fun v => Subst.Lifts.read_actual v)
  intro x y f
  have aux {a b c d : Picture p} (i : a = c) (j : b = d)
      (g : (category p).Hom a b) (k : (category p).Hom c d) : HEq g k := by
    cases i; cases j
    exact heq_of_eq (thin h a b g k)
  exact aux (Subst.Lifts.read_actual x) (Subst.Lifts.read_actual y) _ _

end Picture

open Picture
variable {D : Widths U}

/-- Connectivity is measured by finite paths of incident wires in the
    occurrence diagram. No assumption about a chosen parsing is needed. -/
theorem vertical_strings (h : diagram D p) :
    ∃ f : Ordinary.Fun (presentations p) (Division.category (readDisk p)),
    ∃ g : Ordinary.Fun (Division.category (readDisk p)) (presentations p),
      Bar.seq f g = Bar.ident (presentations p) ∧
      Bar.seq g f = Bar.ident (Division.category (readDisk p)) := by
  have k := (connected_iff D _).mp h
  refine ⟨Bar.seq (ofActual p) (compress k),Bar.seq (expand p) (toActual p),?_,?_⟩
  · change Bar.seq (Bar.seq (ofActual p) (Bar.seq (compress k) (expand p))) (toActual p) = _
    rw [compress_expand]
    exact read_actual_inv p
  change Bar.seq (Bar.seq (expand p) (Bar.seq (toActual p) (ofActual p))) (compress k) = _
  rw [actual_read_inv k]
  exact expand_compress k

theorem disconnected (h : ¬ diagram D p) :
    Nonempty (Bar.Contracts (presentations p)) := by
  apply Classical.byContradiction
  intro u
  exact h ((connected_iff D _).mpr (fun _ _ q => u (Picture.contracts D q)))

theorem free_dichotomy {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    (p : Alphabet.Word (FreeSource.two G)) :
    Nonempty (Bar.Contracts (presentations p)) ∨
    (diagram (PathCode.widths E) p ∧ 2 ≤ number (PathCode.widths E) (readDisk p)) ∨
    (FreeSource.letters₂ G).generated p := by
  by_cases k : (FreeSource.letters₂ G).generated p
  · exact .inr (.inr k)
  by_cases h : diagram (PathCode.widths E) p
  · rcases Nat.lt_or_ge (number (PathCode.widths E) (readDisk p)) 2 with j|j
    · exact .inl (small _ k (Nat.le_of_lt_succ j))
    exact .inr (.inl ⟨h,j⟩)
  exact .inl (disconnected h)

end Panel

end
end WeakUnits.Cells.Plane
