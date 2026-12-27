module
public import WeakUnits.ClassifiedFibres

@[expose] public section

/-! # Computing a strict globular fibre by its two prescribed faces -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
variable {C : Cat} {S : Support C} {x z w : C.Obj} {X Y : Pre C}
    {r : GlobeFaces S z w} {e : Bool → (X.obj z).obj 0} {v : I → (X.obj w).obj 0}

abbrev pair (r : GlobeFaces S z w) (X : Pre C) := joint (X.act (r.face false)) (X.act (r.face true))

abbrev onPair (s : Prop) (r : GlobeFaces S z w) (X : Pre C)
    (e : Bool → (X.obj z).obj 0) (v : I → (X.obj w).obj 0) :=
  Census s (pair r X) (e false,e true) v

variable (r)

theorem side (i) : (S.proper w).has (r.face i) := (S.proper_iff _).mpr (r.misses i)

theorem detect {b b' : (space (S.proper w) X).obj m}
    (h : ∀ i, b.val _ (side r i) = b'.val _ (side r i)) : b = b' := by
  apply Site.Label.ext
  intro x f k
  obtain ⟨i,g,rfl⟩ := r.cover f ((S.proper_iff _).mp k)
  exact (b.natural g _ (side r i)).trans
    ((congrArg ((X.level m).res g) (h i)).trans (b'.natural g _ (side r i)).symm)

def Agrees (S : Support C) (X : Pre C) (e : Bool → (X.obj z).obj 0) : Prop :=
  ∀ {x} (f : C.hom x z), ¬ S.active f → (X.act f).app (e false) = (X.act f).app (e true)

theorem boundary (a : Agrees S X e) :
    ∃ b : (space (S.proper w) X).obj 0, ∀ i, b.val _ (side r i) = e i := by
  obtain ⟨l,h,_⟩ := r.values (X.level 0) e a
  exact ⟨⟨fun f p => l.val f ((S.proper_iff f).mp p),
    fun g f _ => l.natural f g _ _⟩,h⟩

variable {b : (space (S.proper w) X).obj 0}
    (a : ∀ i, b.val _ (side r i) = e i)

def compare (a : ∀ i, b.val _ (side r i) = e i) :
    SimpIso (fibre (pair r X) (e false,e true)).toSimp
      (fibre (evaluate X (S.proper w)) b).toSimp where
  to := {
    app := fun t => ⟨t.val,by
      apply detect r
      intro i
      change (X.act (r.face i)).app t.val = (X.obj z).constant (b.val _ (side r i)) _
      rw [a]
      cases i
      · exact congrArg Prod.fst t.property
      exact congrArg Prod.snd t.property⟩
    natural := fun _ _ => rfl }
  inv := {
    app := fun t => ⟨t.val,by
      refine Prod.ext ?_ ?_
      · exact (Site.Label.at_eq t.property _ (side r false)).trans
          (congrArg (fun y => (X.obj z).constant y _) (a false))
      exact (Site.Label.at_eq t.property _ (side r true)).trans
        (congrArg (fun y => (X.obj z).constant y _) (a true))⟩
    natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

include a in
theorem onPair_iff : onPair s r X e v ↔ Census s (evaluate X (S.proper w)) b v :=
  ⟨fun c => c.send (HEquiv.of_iso (compare r a)) (fun _ => rfl),
    fun c => c.send (HEquiv.of_iso (compare r a).symm) (fun _ => rfl)⟩

end Classified

end
end WeakUnits.Theta.Indexed
