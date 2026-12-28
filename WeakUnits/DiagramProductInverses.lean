module
public import WeakUnits.DiagramUncurrying

@[expose] public section

/-! # Strict two-sided identities for currying relative diagrams -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

theorem same_functor {C D : Relative} {F G : RelFun C D} (h : ∀ x, F.obj x = G.obj x)
    (k : ∀ {x y} (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  obtain ⟨⟨a,b,_,_⟩,_⟩ := F
  obtain ⟨⟨c,d,_,_⟩,_⟩ := G
  have e : a = c := funext h
  subst c
  have p : @b = @d := by
    funext x y f
    exact eq_of_heq (k f)
  subst d
  rfl

theorem Arrow.same {A B M N : RelFun I C} {f : Arrow A B} {g : Arrow M N}
    (a : A = M) (b : B = N) (h : ∀ x, HEq (f.app x) (g.app x)) : HEq f g := by
  subst M
  subst N
  exact heq_of_eq (Arrow.ext fun x => eq_of_heq (h x))

theorem same_row (A : RelFun J (category I C)) (x : J.Obj) :
    (row I x).follow (uncurry A) = atRow A x :=
  same_functor (fun _ => rfl) (fun g => heq_of_eq (inner_leg A x g))

theorem curry_uncurry (A : RelFun J (category I C)) : curry (uncurry A) = A := by
  apply same_functor (same_row A)
  intro x y f
  exact Arrow.same (f := move (uncurry A) f) (g := along A f)
    (same_row A x) (same_row A y) (fun i => heq_of_eq (outer_leg A f i))

theorem uncurry_curry (A : RelFun (product J I) C) : uncurry (curry A) = A := by
  refine same_functor (fun _ => rfl) ?_
  intro x y f
  exact heq_of_eq ((A.mul _ _).symm.trans
    (congrArg A.map (factor (J := J) (I := I) f.1 f.2)))

theorem curry_post (A : RelFun (product J I) C) (F : RelFun C D) :
    curry (A.follow F) = (curry A).follow (post I F) := rfl

theorem uncurry_post (A : RelFun J (category I C)) (F : RelFun C D) :
    uncurry (A.follow (post I F)) = (uncurry A).follow F := by
  refine same_functor (fun _ => rfl) ?_
  intro x y f
  exact heq_of_eq (F.mul _ _).symm

end
end WeakUnits.Ordinary.Diagrams
