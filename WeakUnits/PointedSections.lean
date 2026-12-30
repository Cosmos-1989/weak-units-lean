module
public import WeakUnits.OneFibreLoops

@[expose] public section

/-! # Sections through a chosen vertex and homotopies fixed there -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Pasting.Fillers
open Arc (fibre)
variable {X Y Z : Simp}

theorem pointed_section {p : Map X Y} (t : TrivialFibration p) (x : X.obj 0) :
    ∃ s : Map Y X, s.thenMap p = identity Y ∧ s.app (p.app x) = x := by
  let U := (basepoint (p.app x)).range
  let i : Below U (full Y) := fun _ _ => trivial
  let a : PartialMap U X :=
    ⟨fun _ _ => X.constant x _,fun u _ _ => (X.constant_natural x u).symm⟩
  have e : a.post p = (identity Y).partial.restr i := by
    apply PartialMap.ext
    rintro n _ ⟨_,rfl⟩
    exact p.natural (Arrow.drop n) x
  obtain ⟨s,g,h⟩ := t i a _ e
  exact ⟨s.global,congrArg PartialMap.global h,
    (val_eq g _ ⟨(),Y.constant_zero _⟩).trans (X.constant_zero x)⟩

theorem pointed_tracks {f : Map X Z} {x : X.obj 0}
    (s : Map X (obstruction f (f.app x)))
    (e : s.thenMap (Fork.last _ _) = identity X) (b : s.app x = resting f x) :
    ∃ H : Homotopy ((terminate X).thenMap (basepoint (f.app x))) f,
      ∀ (n : Nat) (u : Arrow n 1), H.run (X.constant x n) u = Z.constant (f.app x) n := by
  let a := s.thenMap (Fork.first _ _)
  refine ⟨⟨fun t u => (a.app t).line.app (u,Arrow.ident _),?_,
    fun t => (a.app t).eq.symm,?_⟩,?_⟩
  · intro i j u t v
    exact (congrArg (fun r : (head (f.app x)).obj i => r.line.app (m := i) (u.comp v,Arrow.ident _))
      (a.natural u t)).trans ((a.app t).line.natural u (v,Arrow.ident _))
  · intro n t
    exact (s.app t).meet.trans (congrArg f.app (congrArg (fun q : Map X X => q.app t) e))
  intro n u
  have c : a.app x = stationary (f.app x) := congrArg (Fork.first _ _).app b
  change (a.app (X.act (Arrow.drop n) x)).line.app (u,Arrow.ident _) = _
  rw [a.natural,c]
  exact Z.constant_natural (f.app x) ((Arrow.ident n).comp (Arrow.drop n))

end WeakUnits.Bar.Diagram.Base
