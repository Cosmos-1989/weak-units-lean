module
public import WeakUnits.AssembledSections

@[expose] public section

/-! # The correction criterion implies the horn lifting property of the glued projection -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
open PathObject MappingPath
open Fillers (inc)
variable {U R : Sub T}
namespace Linking
variable (g : Linking D u p q)

theorem glued_lifts (k : Fills q) (s : g.Corrects) (h : Lifts q (inc U)) :
    Lifts g.projection (inc U) := by
  intro a b r
  obtain ⟨y,t,c⟩ := h (a.post g.outside) b (PartialMap.ext fun x v =>
    (a.val x v).over.symm.trans (val_eq r x v))
  let R := region D b
  let j : Below (overlap U R) R := fun _ h => h.2
  have z : (inside D b).post D.incl = (y.restr (inc R)).post q :=
    PartialMap.ext fun x _ => (val_eq c x trivial).symm
  have f : (g.slice r).post g.send = (y.restr (inc R)).restr j :=
    PartialMap.ext fun x l => (g.slice_send r l.1 l.2).trans (val_eq t x l.1).symm
  obtain ⟨x,l,d,w,v,m,o,boundary⟩ := s j (g.slice r) (inside D b) (y.restr (inc R)) rfl z f
  have e : w.EqualOn ((y.post (steady Y)).restr (inc U)) :=
    fun x h l => val_eq boundary x ⟨l,h⟩
  obtain ⟨y',c',t',v'⟩ := adjust k y w m o e
  have r' : b = y'.post q := (c'.trans c).symm
  have f' := v.symm.trans v'.symm
  exact ⟨g.assemble r' d f',g.restrict_assemble r' d f' r (t'.trans t) l,rfl⟩

theorem glued_fills (k : Fills q) (s : g.Corrects) : Fills g.projection :=
  fun n i h l => g.glued_lifts k s (k n i h l)

theorem extends_of_correction (v : Room V) (a : Sized V p) (b : Sized V q)
    (k : Fills q) (s : g.Corrects) : Extends V D.incl u p :=
  ⟨_,g.projection,g.glued_fills k s,g.sized v a b,⟨g.original⟩⟩

end Linking
end
end WeakUnits.Pasting.Horn.Classifier
