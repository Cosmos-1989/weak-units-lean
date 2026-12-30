module
public import WeakUnits.PackedProducts

@[expose] public section

/-! # Order and changes of names detected by adjacent context squares -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

inductive Turn : Script Z I → Script Z I → Prop
  | first {a b c d : Action Z} (i j : I) (s : Script Z I) : ExchangePair a b c d →
      Turn ((i,a)::(j,b)::s) ((j,c)::(i,d)::s)
  | later (z : I × Action Z) {s t : Script Z I} : Turn s t → Turn (z::s) (z::t)

inductive Turns : Script Z I → Script Z I → Prop
  | done (s) : Turns s s
  | next {s t u : Script Z I} : Turn s t → Turns t u → Turns s u

def Earlier [DecidableEq I] (s : Script Z I) (i j : I) :=
  ∀ t, Turns s t → (labels t).idxOf i < (labels t).idxOf j

def Renames (f : I → J) (p : Script Z I) (q : Script Z J) :=
  Turns (p.map (Prod.map f id)) q

theorem turn_iff {t : Script Z I} : Turn p t ↔ Move p t := by
  constructor
  · intro h
    induction h with
    | first i j s e => exact .first i j s (swap_iff.mp e)
    | later z _ k => exact .later z k
  intro h
  induction h with
  | first i j s e => exact .first i j s (swap_iff.mpr e)
  | later z _ k => exact .later z k

theorem turns_iff {t : Script Z I} : Turns p t ↔ Reach p t := by
  constructor
  · intro h
    induction h with
    | done => exact .refl _
    | next e _ k => exact (Reach.step (turn_iff.mp e)).trans k
  rintro ⟨n,h⟩
  induction h with
  | done => exact .done _
  | next e _ _ k => exact .next (turn_iff.mpr e) k

theorem earlier_eq [DecidableEq I] (s : Script Z I) : Earlier s = before s := by
  funext i j
  apply propext
  simp only [Earlier,before_iff,turns_iff]

theorem renames_packed {v : Script Z K} {u : Script Z L} {f : I → K} {g : J → L}
    (e : d.Fits x y) (r : Run3 x (plain p) x') (t : Run3 y (plain q) y')
    (l : Renames f p v) (k : Renames g q u) :
    Renames (Sum.map f g) (d.packed y x' p q) (d.packed y x' v u) := by
  apply turns_iff.mpr
  change Reach (repaint _ _) _
  rw [Axis.repaint_packed]
  exact e.packed (by rw [plain_repaint]; exact r) (by rw [plain_repaint]; exact t)
    (turns_iff.mp l) (turns_iff.mp k)

end WeakUnits.Rewriting.Syntax
