module
public import WeakUnits.ElementarySequences

@[expose] public section

/-! # All complete deletion sequences have the same length, quotient and reduced presentation -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {a : X.obj x} {b : X.obj y} {p : (theta n).hom x y} {k : Nat}

theorem agreement (s : Sequence X a p b k)
    {c : X.obj z} {q : (theta n).hom x z} {l : Nat} (t : Sequence X a q c l) :
    k = l ∧ y = z ∧ HEq p q ∧ HEq b c := by
  obtain ⟨u,v,e,j⟩ := sound s
  obtain ⟨h,w,f,m⟩ := sound t
  have eq := (thetaClosed n).unique u h (on_generators v) (on_generators w) (e.trans f.symm)
  exact ⟨by rw [eq.1] at j; omega,eq⟩

theorem realize (h : Effective X) (u : Split p) (v : OnGenerators X b)
    (e : X.res p b = a) :
    Sequence X a p b ((Support.thetaSystem n).size x - (Support.thetaSystem n).size y) := by
  obtain ⟨w,q,c,l,s⟩ := normalize h a
  obtain ⟨r,k,f,m⟩ := sound s
  obtain ⟨rfl,i,j⟩ := (thetaClosed n).unique u r (on_generators v) (on_generators k)
    (e.trans f.symm)
  cases eq_of_heq i
  cases eq_of_heq j
  rw [show (Support.thetaSystem n).size x - (Support.thetaSystem n).size y = l by omega]
  exact s

/-- Every split epimorphism has a decomposition by elementary wreath degeneracies. -/
theorem split_sequence (h : Split p) :
    Sequence (yo y) p p ((theta n).unit y)
      ((Support.thetaSystem n).size x - (Support.thetaSystem n).size y) :=
  realize (representable y) h
    ((Effective.check (representable y) _).mpr (inert_nd ((Support.thetaSystem n).inert_id _)))
      ((theta n).right _)

theorem single_step (s : Sequence X a p b 1) :
    ∃ (g : (theta n).Obj) (i : (theta n).hom g x),
      (Support.thetaSystem n).globe g ∧ (Support.thetaSystem n).inert i ∧
        Maximal i ∧ Removes i p := by
  cases s with
  | step i hg hi hm _ d _ tail =>
    cases tail
    rw [(theta n).right]
    exact ⟨_,i,hg,hi,hm,d⟩

theorem length_one (h : Split p) (r :
    (Support.thetaSystem n).size x = (Support.thetaSystem n).size y + 1) :
    ∃ (g : (theta n).Obj) (i : (theta n).hom g x),
      (Support.thetaSystem n).globe g ∧ (Support.thetaSystem n).inert i ∧
        Maximal i ∧ Removes i p := by
  have s := split_sequence h
  rw [r,Nat.add_sub_cancel_left] at s
  exact single_step s

end Quotients
end
end WeakUnits.Theta.Dimension
