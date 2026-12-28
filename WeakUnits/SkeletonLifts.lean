module
public import WeakUnits.RelativeSkeletonTest

@[expose] public section

/-! # Injective lifting for the coskeleton unit via relative lower sections -/

namespace WeakUnits.Theta.Basis
open Site SmallObject
open Pasting (HEquiv WeakMap TrivialFibration)
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {A B X Y Z : Pre C} {x : C.Obj} {n : Nat}

def transpose (b : Basis d H) (g : Transform A (d.right X)) : Transform (lower H A) X :=
  H.extend (b.evaluate g)

theorem transpose_monic (b : Basis d H) :
    Function.Injective (transpose (A := A) (X := X) b) := by
  intro f g e
  have u := congrArg (fun z : Transform ((A.pull H.i).pull H.r) X =>
    H.restrict (F := A.pull H.i) z) e
  unfold transpose at u
  rw [H.restrict_extend,H.restrict_extend] at u
  exact (b.extend_evaluate f).symm.trans ((congrArg b.rightExtend u).trans (b.extend_evaluate g))

theorem transpose_unit (b : Basis d H) (f : Transform A X) :
    transpose b (f.thenMap (d.unit X)) = (cap H A).thenMap f := by
  have e : b.evaluate (f.thenMap (d.unit X)) = f.pull H.i :=
    Transform.ext fun _ _ _ => X.ident _
  exact (congrArg (H.extend (F := A.pull H.i) (X := X)) e).trans (cap_square H f)

theorem transpose_pre (b : Basis d H) (u : Transform A B) (g : Transform B (d.right X)) :
    (restrictMap H u).thenMap (transpose b g) = transpose b (u.thenMap g) := rfl

theorem unit_lifts (b : Basis d H) (k : InjectiveFibrant X)
    (u : Transform A B) (m : Mono u) (w : ∀ x, WeakMap (u.val x)) :
    Lifts u (d.unit X) := by
  intro f g e
  have a : (restrictMap H u).thenMap (transpose b g) = (cap H A).thenMap f :=
    (transpose_pre b u g).trans ((congrArg (transpose b) e.symm).trans (transpose_unit b f))
  obtain ⟨p,l,r⟩ := relative_extension b m w k f (transpose b g) a
  exact ⟨p,l,transpose_monic b ((transpose_unit b p).trans r)⟩

theorem right_injective (b : Basis d H) (k : InjectiveFibrant (X.pull H.i)) :
    InjectiveFibrant (d.right X) := by
  intro A B u m w g
  obtain ⟨p,r⟩ := k (u.pull H.i) (fun x => m (H.i.obj x)) (fun x => w (H.i.obj x)) (b.evaluate g)
  refine ⟨b.rightExtend p,?_⟩
  apply transpose_monic b
  change H.extend (F := A.pull H.i) ((u.pull H.i).thenMap (b.evaluate (b.rightExtend p))) =
    H.extend (b.evaluate g)
  rw [b.evaluate_extend,r]

end
end WeakUnits.Theta.Basis
