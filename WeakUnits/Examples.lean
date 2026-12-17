module
public import WeakUnits.Units
public import WeakUnits.Matching

@[expose] public section
/-!
# Nontrivial instances

Labels have a weight and a tag. Components only remember the weight.
An idempotent up to components need not give an identity on actual labels.
On the four-dimensional side there are many parallel three-arrows, and
only strictly positive ones are selected. Each composite has two possible
raw outputs. This tests descent and closure at the same time.
-/

namespace WeakUnits.Examples
open WeakUnits.Units WeakUnits.Fibres WeakUnits.Matching WeakUnits.Globular

abbrev Label := Nat × Bool

def weight : Setoid Label where
  r a b := a.1 = b.1
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem add_eq {x y z w : Nat} (h : x = y) (k : z = w) : x + z = y + w := by
  rw [h,k]

def tagged : System Unit (fun _ _ => Label) where
  rel _ _ := weight
  mul a b := (a.1 + b.1,a.2)
  respects h k := add_eq h k
  assoc a b c := Nat.add_assoc a.1 b.1 c.1

theorem weak_units (e : Label) : Weak tagged (x := ()) e ↔ e.1 = 0 := by
  rw [weak_iff]
  constructor
  · intro h
    have z := h.1 (y := ()) (0,false)
    exact z
  · intro h
    constructor
    · intro y a
      change e.1 + a.1 = a.1
      rw [h, Nat.zero_add]
    · intro y a
      change a.1 + e.1 = a.1
      rw [h,Nat.add_zero]

theorem no_strict_left_unit :
    ¬ ∃ e : Label, ∀ a : Label, tagged.mul (x := ()) (y := ()) (z := ()) e a = a := by
  rintro ⟨e,h⟩
  have x : e.2 = false := congrArg Prod.snd (h (0,false))
  have y : e.2 = true := congrArg Prod.snd (h (0,true))
  exact Bool.false_ne_true (x.symm.trans y)

def base : Skeleton Nat where
  face _ := Unit
  src _ _ := ()
  tgt _ _ := ()
  join _ := Nat.add
  congr _ _ _ _ _ _ _ _ _ := ⟨rfl,rfl⟩

theorem lower : LowerLaws base where
  below _ _ _ _ _ _ := ⟨rfl,rfl⟩
  ends _ _ _ _ := ⟨rfl,rfl⟩
  above _ _ _ := ⟨fun _ _ => (),fun _ _ _ => ⟨rfl,rfl⟩⟩
  assoc _ a b c _ _ := Nat.add_assoc a b c
  interchange _ _ _ a b c d _ _ _ _ := by
    change a + b + (c + d) = a + c + (b + d)
    omega

def wall (a b : Nat) : Pair base := ⟨a,b,fun _ => ⟨rfl,rfl⟩⟩

theorem actual_seam (a b c d : Nat) : Match 3 (wall a b) (wall c d) ↔ b = c := by
  unfold Match
  rw [dite_eq_right (by decide : ¬ (3 : Fin 4).val < 3)]
  rfl

abbrev labels (_ : Pair base) := Label
def fills : Fill labels (Shape base) := fun _ a b c => c.1 = a.1 + b.1

theorem possible : Coherence (P := Shape base) (X := labels) (fun _ => weight) fills := by
  constructor
  · intro i a b c d e f ab dc bc ae x y z
    exact ⟨(x.1+y.1,false),(y.1+z.1,true),(x.1+y.1+z.1,false),(x.1+(y.1+z.1),true),
      rfl,rfl,rfl,rfl,Nat.add_assoc _ _ _⟩
  · intro i j a b c d e f g h k ij ab cd ef ac bd gh x y z w
    have eq : x.1+y.1+(z.1+w.1) = x.1+z.1+(y.1+w.1) := by omega
    exact ⟨(x.1+y.1,false),(z.1+w.1,true),(x.1+z.1,true),(y.1+w.1,false),
      (x.1+y.1+(z.1+w.1),false),(x.1+z.1+(y.1+w.1),true),rfl,rfl,rfl,rfl,rfl,rfl,eq⟩

/-- All four directions, restricted to positive three-arrows. -/
theorem positive_boundaries :
    ∃ m : Ops (fun _ => Quotient weight) (Restricted base (0 < ·)),
      Matched (Y := fun _ => Quotient weight) (S := base) (sel := (0 < ·)) m ∧
      ∀ i (a b : Selected base (0 < ·)), Match i a.val b.val →
        ∃ (c : Selected base (0 < ·)) (p : Restricted base (0 < ·) i a b c),
          ∀ x y : Label, ∀ tag : Bool, m p (Quotient.mk weight x) (Quotient.mk weight y) =
            Quotient.mk weight (x.1 + y.1,tag) := by
  have sub : ∀ i a b, base.tgt i a = base.src i b → 0 < a → 0 < b → 0 < base.join i a b := by
    intro i a b _ ha hb
    change 0 < a + b
    omega
  obtain ⟨m,laws,calcF⟩ := selected_products_total (X := labels) lower (fun _ => weight) fills
    (by intro i a b c p x y; exact ⟨(x.1+y.1,false),rfl⟩)
    (by intro i a b c p x xx y yy z zz hx hy hz ht; exact Eq.trans hz (Eq.trans (add_eq hx hy) (Eq.symm ht)))
    possible sub
  refine ⟨m,laws,?_⟩
  intro i a b h
  obtain ⟨c,p,_,formula⟩ := calcF i a b h
  exact ⟨c,p,fun x y tag => formula x y (_,tag) rfl⟩

end WeakUnits.Examples
