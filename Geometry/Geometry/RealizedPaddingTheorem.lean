module
public import Geometry.RealizedWirePadding

@[expose] public section

/-! # Lemma 10.3 for a given word without any hypothesis on repeated labels -/
namespace WeakUnits.Geometry.IntervalWords
open CategoryTheory Opposite
open scoped Simplicial
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (presentations)
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Panel Cells.Plane.Tiling
open Cells.Plane.Band Cells.Plane.Ribbon Cells.Plane.PathCode Cells.Plane.Paths
open Cells.Plane.Tiling.Wires
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x : Tile G} {p : Alphabet.Word (two G)}
noncomputable section
/-- One substitution works for the original strings and for the entire
punctured presentation nerve. The latter acts on the separately named
word. On strings the inverse renaming is literal erasure. -/
theorem lemma_10_3 (h : Panel.diagram (widths E) p)
    (d : 2 ≤ number (widths E) (readDisk p)) :
    ∃ (K : (paths E).Ends → Type) (t : ∀ w, K w → G w) (y : Tile K)
      (j : StringOf (readDisk p) → StringOf y) (R : Amount K) (f : Subst K (Adjoin K))
      (u : Backwards (readDisk p) y t j)
      (i : Pasting.SimpIso (stringNerve (readDisk p)) (stringNerve y))
      (e : (Subst.rename t).act y = readDisk p),
      Names (widths E) (readDisk p) y t ∧
      optimal y R ∧ Insertions R f ∧ conclusion y f ∧
      i.to = Bar.induced (stringMap u.1) ∧ i.inv = Bar.induced (stringMap (changeOrdered e)) ∧
      (realize (i.to.thenMap (Bar.induced (substitute f y)))).hom.Nullhomotopic ∧
      (realize (Bar.induced (Term.change f.nerve (disk y)))).hom.Nullhomotopic ∧
      ∀ q, Term.Factor (pureNerve (two (Adjoin K))) q (f.word (disk y)) →
        decrease (widths E) y (readDisk q) := by
  have a := (Ports.connected_iff _ _).mp h
  obtain ⟨K,t,y,j,R,f,n,u,b,m,c,_⟩ := Wires.lemma_10_3 _ a d
  obtain ⟨i,e,v,w,l⟩ := across_names u c
  have s : Seamless y := (Subst.rename t).seamless (by rw [e]; exact a)
  exact ⟨K,t,y,j,R,f,u,i,e,n,b,m,c,v,w,l,real_conclusion s c⟩

end
end WeakUnits.Geometry.IntervalWords
