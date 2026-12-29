module
public import WeakUnits.PathEndpointChange

@[expose] public section

/-! # Pasting two homotopies without changing the first one on a prescribed subspace -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

open Classical
variable {Z : Space.{1} 1} {i : Hom X Y} {u v : Hom (cylinder Y) Z}

theorem paste (d : Fibrant Z) (start : evaluate v 0 = evaluate u 1)
    (fixes : (cyl i).comp v = (forget X).comp (i.comp (evaluate u 1))) :
    ∃ w : Hom (cylinder Y) Z, evaluate w 0 = evaluate u 0 ∧
      evaluate w 1 = evaluate v 1 ∧ (cyl i).comp w = (cyl i).comp u := by
  have m : Mono (incl (wall i)) := fun _ _ _ _ h => Subtype.ext h
  have e : (incl (wall i)).comp u = evaluate (vary i u v fixes) 0 := by
    apply Hom.ext
    rintro p k ⟨⟨t,y⟩,_⟩
    change u.app (t,y) = change u v (atTime 0 k) t y
    unfold change
    split
    · next h => subst t; exact app_eq start.symm y
    rfl
  obtain ⟨b,_,r⟩ := Vertices.extend m d u (vary i u v fixes) e
  have eq {p k} (t : Delta k 1) (y : Y.pt p k) (h : (wall i).has (t,y)) :
      (evaluate b 1).app (t,y) = change u v (atTime 1 k) t y :=
    app_eq r (atTime 1 k,⟨(t,y),h⟩)
  refine ⟨evaluate b 1,Hom.ext fun {p k} y => ?_,Hom.ext fun {p k} y => ?_,Hom.ext ?_⟩
  · exact (eq (atTime 0 k) y (.inr (.inl rfl))).trans (ite_eq_right (distinct k))
  · exact (eq (atTime 1 k) y (.inr (.inr rfl))).trans (ite_eq_left rfl)
  rintro p k ⟨t,x⟩
  exact (eq t (i.app x) (.inl ⟨x,rfl⟩)).trans (unchanged fixes _ _ _)

end Edges
end
end WeakUnits.Rezk.Kan.MG
