module
public import WeakUnits.FunctorialClasses

@[expose] public section

/-! # Preservation up to equivalence on every layer in Definition 7.1 -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

variable {C : Type} {T : Signature C d w} {f : FaceMap S T} {A' : Layer T}
    {V : Tower w A'.next n} {X : Tower w S n} {Y : Tower w T n}

def keeps (h : d < w) (p : Step f A A') (q : Strict p.next U V) : Prop :=
  ∀ (a : B) (D : Binary h U a) (D' : Binary h V (f.map a))
    (x : A.X a) (t : Cells.Hom U.layer x x), WeakUnit D t →
    ∃ v : Cells.Hom V.layer (p.val a x) (p.val a x),
      WeakUnit D' v ∧ equivalent V _ ((head q).val _ t) v

theorem keeps_iff (r : (step h A U).Recursive) (s : (step h A' V).Recursive)
    (p : Step f A A') (q : Strict p.next U V) :
    keeps h p q ↔ Strict.keepsCells h p q := by
  constructor
  · intro g a x t e
    exact (maps_to_unit s (exists_binary s _) _).mpr
      (g a (exists_binary r a) (exists_binary s _) x t ((weak_iff r _ _).mpr e))
  intro g a D D' x t e
  exact (maps_to_unit s D' _).mp (g a x t ((weak_iff r D _).mp e))

/-- Preservation up to equivalence at every layer. -/
def Preserves : {B C : Type} → {d n : Nat} → {S : Signature B d w} →
    {T : Signature C d w} → {f : FaceMap S T} → {X : Tower w S n} → {Y : Tower w T n} →
    Strict f X Y → Prop
  | _,_,_,_,_,_,_,_,_,.last _ => True
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ _ _ _ p q =>
      keeps h p q ∧ Preserves q

theorem preserves_iff (r : X.Recursive) (s : Y.Recursive) (u : Strict f X Y) :
    Preserves u ↔ u.preservesCells := by
  induction u with
  | last => exact Iff.rfl
  | step p q ih =>
    rw [Preserves,Strict.preservesCells]
    exact and_congr (keeps_iff r s p q) (ih r.tail s.tail)

theorem morphism (r : Functorial X) (s : Functorial Y) (u : Strict f X Y) :
    Preserves u ↔ u.Marked :=
  let R := (functorial_iff _).mp r
  let S := (functorial_iff _).mp s
  (preserves_iff R S u).trans (Strict.marked_cells R S u).symm

theorem realizes_dk (r : Functorial X) (s : Functorial Y) {u : Strict f X Y}
    (e : Preserves u) :
    (∀ a, Pointwise (Strict.Marked.action ((morphism r s u).mp e) a)) ↔ u.DK :=
  Strict.criterion ((functorial_iff _).mp r) ((functorial_iff _).mp s) _

end
end WeakUnits.Cells.Native.Tower.Tensor
