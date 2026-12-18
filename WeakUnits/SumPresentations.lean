module
public import WeakUnits.SumDiagrams

@[expose] public section

/-! # Coproducts of marked universal presentations -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

def marks (A : ∀ i, Marking B (E i)) : Marking B (sum E) :=
  ⟨fun j t => (A t.1).has j t.2⟩

def markedMaps (A : ∀ i, Marking B (E i)) (T : Pre C) :
    SimpIso ((marks A).valid T).toSimp (pi (fun i => ((A i).valid T).toSimp)) where
  to := ⟨fun r i => ⟨(maps E (restrict W T)).to.app r.val i,
    fun j t h => r.property j ⟨i,t⟩ h⟩,fun _ _ => rfl⟩
  inv := ⟨fun r => ⟨(maps E (restrict W T)).inv.app (fun i => (r i).val),
    fun j t h => (r t.1).property j t.2 h⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

open Disks (globes)
open Realization (Presents test)
variable {E : I → Space (site n)} {Y : I → Pre (theta n)}
    (A : ∀ i, Marking (globes n) (E i)) (p : ∀ i, Mor (E i) (restrict (site n) (Y i)))
    (h : ∀ i, ((A i).valid (Y i)).has (p i).plain)

abbrev sumMap : Mor (sum E) (restrict (site n) (fullSum Y)) := arrowSum p

def includeSum (Y : I → Pre C) (i : I) : Transform (Y i) (fullSum Y) :=
  Entire.transform (inj (fun j => Entire.whole (Y j)) i)

include h in
theorem valid_sum : ((marks A).valid (fullSum Y)).has (sumMap p).plain :=
  fun j t a => (((A t.1).post (includeSum Y t.1)).app ⟨(p t.1).plain,h t.1⟩).property j t.2 a

theorem presents_sum (q : ∀ i, Presents (A i) (p i) (h i)) :
    Presents (marks A) (sumMap p) (valid_sum A p h) := by
  intro T k
  have r : Fibrant (restrict (site n) T) :=
    (Forms.thetaForms n).restrict_fibrant k.fibrant.injective
  have z := Pasting.Families.equiv (f := fun i => test (A i) (p i) (h i) T)
    (fun i => q i T k) (fun i => Entire.mapping_kan (Y i) k.fibrant.injective)
    (fun i => (A i).kan r)
  exact HEquiv.cancel_right (HEquiv.of_iso (markedMaps A T)) ((HEquiv.of_iso (fullMaps Y T)).comp z)
end
end Assembly

end Positive
end WeakUnits.Theta
