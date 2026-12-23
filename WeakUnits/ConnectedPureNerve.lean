module
public import WeakUnits.RootPresentations

@[expose] public section

/-! # Connectedness of the category of nontrivial pure presentations -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite
namespace Diagram

variable {N : System initial.{0} (site n)} {p : PureSite.Term.Cell (pureNerve N)}

theorem constant_on_presentations (u : Descends N)
    {H : PureSite.Term.Presentation p → Prop} (v : Invariant H) (i j : PureSite.Term.Presentation p) :
    H i ↔ H j := by
  obtain ⟨F,_,t⟩ := u.exists_mark (marking v)
  have eq (s : PureSite.Term.Presentation p) : F PUnit.unit p ↔ H s := by
    rcases s with ⟨x,k,l,z,e⟩
    cases x with
    | none => exact (k trivial).elim
    | some x =>
      have w : total N (asProfile k) (a := PUnit.unit) z = p := e
      have r := (iff_of_eq (congrArg (F PUnit.unit) w.symm)).trans
        (t (P := asProfile k) l (a := PUnit.unit) z)
      exact r.trans ⟨fun m => m w,fun s _ => s⟩
  exact (eq i).symm.trans (eq j)

theorem connected_from (u : Descends N) (i : PureSite.Term.Presentation p) :
    Obstruction.Connected (PureSite.Term.presentations p).Hom i := by
  let H (j : PureSite.Term.Presentation p) :=
    Nonempty (Obstruction.Route (PureSite.Term.presentations p).Hom i j)
  have v : Invariant H := by
    intro a b f
    exact ⟨fun ⟨r⟩ => ⟨.next r f⟩,fun ⟨r⟩ => ⟨.prev r f⟩⟩
  exact fun j => (constant_on_presentations u v i j).mp ⟨.start⟩

/-- Lemma 9.1 in every positive degree of a free extension. -/
theorem connected (u : Descends N) {r : Arity (headLayer N)} (v : Decomposes N r)
    (w : 1 < weight N PUnit.unit r p) :
    ∃ i, Obstruction.Connected (PureSite.Term.presentations p).Hom i := by
  obtain ⟨i⟩ := exists_presentation v w
  exact ⟨i,connected_from u i⟩

end Diagram

end Native
end
end WeakUnits.Cells
