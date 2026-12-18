module
public import WeakUnits.RestrictedRetraction

@[expose] public section

/-! # Completeness pulls back to a family cut out by fixed base data -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

open Track
namespace Degeneracy
variable {d : Map Y X} {p : Map X Z} {r : Map X Y} {e : Map B A} {s : Map A B}
    {i : Map A X} {j : Map B Y}

variable (w : Full i p) (sq : Square i j d r e s)

include sq in
theorem to_saturation (x : A.obj n) (a : e.saturation.has x) : d.saturation.has (i.app x) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨b,rfl⟩ := B.quotient_onto n c
  have z := (e.quotient_natural b).trans h
  refine ⟨Y.quotient.app (j.app b), (d.quotient_natural _).symm.trans ?_⟩
  rw [← sq.down,i.quotient_natural,i.quotient_natural,z]

include w sq in
theorem test_of_deform (H : Deform d r p) :
    Vertical.Anodyne (inside e.range e.saturation) ∧
    ∀ {n} (t : A.obj n), e.saturation.has t ↔ d.saturation.has (i.app t) := by
  have eq : e.saturation = inverseImage i d.saturation :=
    Sub.ext fun t => ⟨to_saturation sq t,from_saturation H w sq t⟩
  refine ⟨?_,fun t => ⟨to_saturation sq t,from_saturation H w sq t⟩⟩
  rw [eq]
  let t := restrict H w
  have stay {n} (x : A.obj n) (a : (inverseImage i d.saturation).has x) (u : Arrow n 1) :
      (inverseImage i d.saturation).has (t.val (m := n) (x,u) a) :=
    to_saturation sq _ (Track.sat t x a
      ((start H w sq x a).symm ▸ e.sat _) u)
  have slide : Vertical.Slide (inside e.range (inverseImage i d.saturation)) :=
    { run := fun x u => ⟨_,stay x.val x.property (Arrow.time u)⟩
      nat := fun g x u => Subtype.ext (t.natural (Arrow.fromOp g) (x.val,Arrow.time u) x.property).symm
      land := fun x => ⟨_,(start H w sq x.val x.property).symm⟩
      stay := by
        rintro n ⟨_,v⟩ u ⟨x,rfl⟩
        exact ⟨x,(fixed H w sq x v (Arrow.time u)).symm⟩
      finish := fun x => Subtype.ext (finish H w _ _) }
  intro K Z V h
  exact slide.anodyne h

include w sq in
theorem test (k : OverBase d r p) :
    Vertical.Anodyne (inside e.range e.saturation) ∧
    ∀ {n} (t : A.obj n), e.saturation.has t ↔ d.saturation.has (i.app t) :=
  (deform k).elim (fun H => test_of_deform w sq H)

end Degeneracy
end WeakUnits.Pasting
