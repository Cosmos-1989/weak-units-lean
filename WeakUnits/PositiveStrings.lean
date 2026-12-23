module
public import WeakUnits.WordFibre
public import WeakUnits.ComparisonDegrees

@[expose] public section

/-! # The pure nerve of positive chains in a category with additive length -/
namespace WeakUnits.Interval.Length
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term
noncomputable section
variable {C : Type} {A : Category C} (L : Length A) {m n : Nat}

abbrev Position := (siteCat 1).Obj
abbrev onLine (n : Nat) : Position :=
  some ⟨OrdinalShape.std n,Rect.pure_block (n := 0) (t := ()) ⟨0,fun _ h => h⟩ n⟩

abbrev Strings (A : Category C) (n : Nat) := {p : Chain A n // p.Positive}

include L in
theorem positive_res {p : Chain A n} (h : p.Positive) {f : Pasting.Arrow m n}
    (u : Increasing f) : (p.res f).Positive := by
  intro i
  obtain ⟨j,e⟩ := u.hits i
  exact L.pos (Nat.lt_of_lt_of_le (L.ne (h j)) (L.cross p e))

def carriers (A : Category C) : Position → Type
  | none => Empty
  | some x => Strings A (Shape.len x.val)

def reindex : ∀ {a b : Position}, (siteCat 1).hom a b → carriers A b → carriers A a
  | _,none,_,s => nomatch s
  | none,some _,f,_ => nomatch f
  | some _,some _,f,s => ⟨s.val.res (Hom.outer f.val),L.positive_res s.property f.property.1⟩

def pureNerve : SetPre (siteCat 1) where
  obj := carriers A
  res := reindex L
  ident := by
    rintro (_|a) s
    · cases s
    rfl
  comp := by
    intro a b c f g t
    cases c with
    | none => cases t
    | some c =>
      cases b with
      | none => cases g
      | some b =>
        cases a with
        | none => cases f
        | some a => rfl

variable {L}

theorem total_value {a : Augmented.Shape (region 1)}
    (t : ¬ low 1 (some a)) (s : L.pureNerve.obj (some a)) :
    (Term.total (P := L.pureNerve) t s).val.total = s.val.total :=
  s.val.res_active (principal_active t).1

theorem high (n : Nat) (h : 0 < n) : ¬ low 1 (onLine n) :=
  (tall_iff 1 (OrdinalShape.std n)).mp ⟨⟨0,h⟩,trivial⟩

theorem nonglobe (n : Nat) (h : 1 < n) : ¬ (system 1).globe (onLine n) :=
  fun e => Nat.not_le_of_lt h e.1

end
end WeakUnits.Interval.Length
