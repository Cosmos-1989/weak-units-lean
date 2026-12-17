module
public import WeakUnits.Coskeleton

@[expose] public section

/-! # Right Kan extension along a split truncation

The two mutually inverse constructions act on all simplicial presheaves.
The value in the skeleton coordinates is computed before taking components.
-/
namespace WeakUnits.Theta.Basis
open Site
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {X Y : Pre C} {x y z : C.Obj} {n : Nat} (b : Basis d H)

def evaluate (b : Basis d H) (a : Transform Y (d.right X)) :
    Transform (Y.pull H.i) (X.pull H.i) where
  val w :=
    { app := fun t => Label.val ((a.val _).app t) _ (d.source (C.unit _) (b.included w))
      natural := fun u t => Label.at_eq ((a.val _).natural u t) _ (d.source _ (b.included w)) }
  natural := by
    intro v w n f t
    let p : Label (d.sk (H.i.obj w)) (X.level n) := (a.val _).app t
    have e := Label.at_eq (a.natural (H.i.map f) t) _ (d.source (C.unit _) (b.included v))
    exact e.trans ((p.congr _ _ ((C.left (H.i.map f)).trans (C.right _).symm)).trans
      (p.natural (H.i.map f) _ (d.source (C.unit _) (b.included w))))
noncomputable def rightExtend (b : Basis d H) (a : Transform (Y.pull H.i) (X.pull H.i)) :
    Transform Y (d.right X) where
  val x :=
    { app := fun t => b.up (K := X.level _) (z := x)
        { app := fun f => (a.val _).app ((Y.act f).app t)
          natural := fun f g => (congrArg (a.val _).app (Y.comp (H.i.map f) g t).symm).trans
            (a.natural f _) }
      natural := by
        intro m n u t
        apply Label.ext
        intro y f h
        change (X.act (H.projection y)).app ((a.val (H.r.obj y)).app
          ((Y.act (b.descend f h)).app ((Y.obj x).act u t))) =
          (X.obj y).act u ((X.act (H.projection y)).app ((a.val _).app ((Y.act _).app t)))
        erw [(Y.act _).natural,(a.val _).natural,(X.act _).natural] }
  natural := by
    intro x y n f t
    apply Label.ext
    intro z g h
    change (X.act (H.projection z)).app ((a.val (H.r.obj z)).app
      ((Y.act (b.descend g h)).app ((Y.act f).app t))) =
      (X.act _).app ((a.val _).app ((Y.act (b.descend (C.mul g f) _)).app t))
    erw [Y.comp,b.target g f _ h]

theorem evaluate_extend (a : Transform (Y.pull H.i) (X.pull H.i)) :
    b.evaluate (b.rightExtend a) = a := by
  apply Transform.ext
  intro w n t
  let q : NatMap ((yo (H.i.obj w)).pull H.i) ((X.level n).pull H.i) :=
    { app := fun f => (a.val _).app ((Y.act f).app t)
      natural := fun f g => (congrArg (a.val _).app (Y.comp (H.i.map f) g t).symm).trans
        (a.natural f _) }
  exact (b.down_up q (C.unit _)).trans (congrArg (a.val w).app (Y.ident t))

theorem extend_evaluate (a : Transform Y (d.right X)) :
    b.rightExtend (b.evaluate a) = a := by
  apply Transform.ext
  intro x n t
  let p : Label (d.sk x) (X.level n) := (a.val _).app t
  refine Eq.trans ?_ (b.up_down p)
  apply Label.ext
  intro y f h
  let g := b.descend f h
  have u := d.source (C.unit _) (b.included (H.r.obj y))
  have e := Label.at_eq (a.natural g t) _ u
  exact congrArg ((X.act (H.projection y)).app) (e.trans (p.congr _ _ (C.left g)))

theorem rightKan (a : Transform (Y.pull H.i) (X.pull H.i)) :
    ∃ r : Transform Y (d.right X), b.evaluate r = a ∧
      ∀ r', b.evaluate r' = a → r' = r :=
  ⟨b.rightExtend a,b.evaluate_extend a,fun r' h =>
    (b.extend_evaluate r').symm.trans (congrArg b.rightExtend h)⟩

end WeakUnits.Theta.Basis
