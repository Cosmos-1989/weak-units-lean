module
public import WeakUnits.GluedLabels
public import WeakUnits.PartialGluing
public import WeakUnits.BoundaryFillers

@[expose] public section

/-! # Relative extension of a fibrewise homotopy for a horn fibration -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
open PathObject MappingPath
open Fillers (inc)
variable {U R : Sub T}

theorem steady_end (i : Fin 2) (x : X.obj n) :
    (ev X i).app ((steady X).app x) = x := X.ident _

theorem steady_over (f : Map X Y) (x : X.obj n) :
    (paths f).app ((steady X).app x) = (steady Y).app (f.app x) :=
  Map.ext fun a => f.natural a.2 _

theorem adjust (k : Fills q) (y : PartialMap (full T) Y) (w : PartialMap R (path Y))
    (finish : w.post (ev Y 1) = y.restr (inc R))
    (over : w.post (paths q) = ((y.post q).post (steady B)).restr (inc R))
    (fixed : w.EqualOn ((y.post (steady Y)).restr (inc U))) :
    ∃ z : PartialMap (full T) Y, z.post q = y.post q ∧ z.restr (inc U) = y.restr (inc U) ∧
      z.restr (inc R) = w.post (ev Y 0) := by
  let h := (y.post (steady Y)).restr (inc U)
  let t := w.glue h fixed
  have l : t.post (ev Y 1) = y.restr (inc (R.union U)) := by
    apply PartialMap.ext
    rintro n x (a|a)
    · exact (congrArg (ev Y 1).app (w.first h fixed x a)).trans (val_eq finish x a)
    exact (congrArg (ev Y 1).app (w.second h fixed x a)).trans (steady_end _ _)
  have d : t.post (paths q) = ((y.post q).post (steady B)).restr (inc (R.union U)) := by
    apply PartialMap.ext
    rintro n x (a|a)
    · exact (congrArg (paths q).app (w.first h fixed x a)).trans (val_eq over x a)
    exact (congrArg (paths q).app (w.second h fixed x a)).trans (steady_over _ _)
  obtain ⟨a,r,_,s⟩ := Fork.lift (f := q) (g := ev B 1) (a := ev Y 1) (b := paths q)
    (e := fun _ => rfl) (endpoint k 1) (inc (R.union U)) t y ((y.post q).post (steady B))
    (PartialMap.ext fun _ _ => (steady_end _ _).symm) l d
  refine ⟨a.post (ev Y 0),PartialMap.ext ?_,PartialMap.ext ?_,PartialMap.ext ?_⟩
  · exact fun x b => (congrArg (ev B 0).app (val_eq s x b)).trans (steady_end _ _)
  · exact fun x b => (congrArg (ev Y 0).app
      ((val_eq r x (.inr b)).trans (w.second h fixed x b))).trans (steady_end _ _)
  exact fun x b => congrArg (ev Y 0).app ((val_eq r x (.inl b)).trans (w.first h fixed x b))

end
end WeakUnits.Pasting.Horn.Classifier
