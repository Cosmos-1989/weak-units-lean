module
public import WeakUnits.CellUnits

@[expose] public section

/-! # Morphism and equivalence tests stated solely on the underlying cells -/

namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf ClassOf Related atoms down)
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {a : B}

open Coord
variable {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
   {U : Tower w A.next n} {V : Tower w A'.next n}
   {X : Tower w S n} {Y : Tower w T n}

def keepsCells (h : d < w) (p : Step f A A') (q : Strict p.next U V) : Prop :=
  ∀ a (x : A.X a) (t : Cells.Hom U.layer x x), UnitCell h U t →
    UnitCell h V (x := p.val _ x) ((head q).val _ t)

theorem keeps_iff (r : (Tower.step h A U).Recursive) (s : (Tower.step h A' V).Recursive)
    (p : Step f A A') (q : Strict p.next U V) : Keeps r s p q ↔ keepsCells h p q := by
  constructor
  · intro k a x t v
    have b := k a x (name U t) ((unit_iff r t).mpr v)
    rw [natural] at b
    exact (unit_iff s _).mp b
  intro k a x t
  obtain ⟨v,rfl⟩ : ∃ v : Cells.Hom U.layer x x, name U v = t := ⟨_, name_read t⟩
  rw [natural]
  exact fun u => (unit_iff s _).mpr (k a x v ((unit_iff r v).mp u))

def preservesCells : {B C : Type} → {d n : Nat} → {S : Signature B d w} →
    {T : Signature C d w} → {f : FaceMap S T} → {X : Tower w S n} → {Y : Tower w T n} →
    Strict f X Y → Prop
  | _,_,_,_,_,_,_,_,_,.last _ => True
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ _ _ _ p q =>
      keepsCells h p q ∧ preservesCells q

theorem marked_cells (r : X.Recursive) (s : Y.Recursive) (u : Strict f X Y) :
    Marked u ↔ preservesCells u := by
  induction u with
  | last p => exact ⟨fun _ => trivial,fun _ _ i => Fin.elim0 i⟩
  | step p q ih =>
    exact (marked_iff r s).trans
      (and_congr (keeps_iff r s p q) (ih r.tail s.tail))

def cellDK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {U : Tower w S n} → {V : Tower w T n} → Strict f U V → Prop
  | _,_,_,_,_,_,_,_,_,.last p => ∀ a, Function.Injective (p.val a) ∧ Function.Surjective (p.val a)
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A' _ V p q =>
    p.OntoMod (equivalent (Tower.step h A' V)) ∧ cellDK q

theorem dk_cells (s : Y.Recursive) (u : Strict f X Y) : DK u ↔ cellDK u := by
  induction u with
  | last => exact Iff.rfl
  | step p q ih =>
    rw [DK,cellDK,related s]
    exact and_congr Iff.rfl (ih s.tail)

theorem pointwise_cells (r : X.Recursive) (s : Y.Recursive) {u : Strict f X Y}
    (e : u.Marked) : (∀ a, Realization.Pointwise (Marked.action e a)) ↔ cellDK u :=
  (criterion r s e).trans (dk_cells s u)

end
end WeakUnits.Cells.Native.Tower.Strict
