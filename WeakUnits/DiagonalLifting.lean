module
public import WeakUnits.DiagonalFamily

@[expose] public section

/-! # Relative lifting for the diagonal of a bisimplicial map -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

open Horn
variable {S : Pasting.Sub (simplex n)} {u : Arrow k n} {v : Arrow m n}
noncomputable section

def Injective {C : Cat} {B D : Pre C} (f : Transform B D) :=
  ∀ {U V : Pre C} (i : Transform U V), SmallObject.Mono i →
    (∀ x, VerticalTest (i.val x)) → SmallObject.Lifts i f

def descend (w : PartialMap S (row X n)) : PartialMap S (diag X) where
  val u h := (X.obj _).act u (w.val u h)
  natural := by
    intro k m f u h
    have a : w.val (f.comp u) (S.stable f h) = (X.act f).app (w.val u h) := w.natural f u h
    refine (congrArg ((X.obj k).act (f.comp u)) a).trans ?_
    exact ((X.obj k).comp f u _).symm.trans
      (congrArg ((X.obj k).act f) ((X.act f).natural u _).symm)

theorem agree (p : PartialMap S (diag X)) (z : Transform (columns S).total X)
    (e : (Variable.inc (enlarge S)).thenMap z = (crossFamily p).pack) :
    descend (top z) = p := by
  refine PartialMap.ext fun u h => ?_
  refine ((z.val _).natural u ⟨⟨u,h⟩,Arrow.ident _,trivial⟩).symm.trans ?_
  exact (SmallObject.apply_eq e ⟨⟨u,h⟩,u,pair_self h⟩).trans (diagonal_value p h)

variable {f : Transform X Y} {j : Below S (Pasting.full _)}

theorem diagonal_lift (k : Injective f) (l : Pasting.Lifts (rowMap f n) j) :
    Pasting.Lifts (diagMap f) j := by
  intro p b e
  let y := b.val (Arrow.ident n) trivial
  have d : (crossFamily p).pack.thenMap f =
      (Variable.inc (enlarge S)).thenMap (fullFamily (X := Y) S y).pack := by
    apply Transform.ext
    rintro i m ⟨⟨u,h⟩,v,g⟩
    obtain ⟨q,s,t⟩ := g.choose_spec
    have r : (f.val n).app (p.val _ q) = read Y g.choose g.choose y :=
      (val_eq e _ q).trans (b.natural g.choose (Arrow.ident n) trivial)
    refine (read_map f u v (p.val _ q)).trans ?_
    exact (congrArg (read Y u v) r).trans
      ((read_comp Y u v g.choose g.choose y).trans (by rw [s,t]; rfl))
  obtain ⟨z,eq,bot⟩ := k _ (Variable.mono (enlarge S)) (vertical_test S) _ _ d
  let r : PartialMap (Pasting.full (simplex n)) (row Y n) :=
    ⟨fun u _ => (Y.act u).app y,fun a u _ => (Y.comp a u y).symm⟩
  have g : (top z).post (rowMap f n) = r.restr j := by
    apply PartialMap.ext
    intro m u h
    exact (SmallObject.apply_eq bot ⟨⟨u,h⟩,Arrow.ident _,trivial⟩).trans ((Y.obj m).ident _)
  obtain ⟨w,a,t⟩ := l _ _ g
  refine ⟨descend w,(congrArg descend a).trans (agree p z eq),?_⟩
  apply PartialMap.ext
  intro m u h
  exact ((f.val m).natural u (w.val u h)).trans ((congrArg ((Y.obj m).act u) (val_eq t u h)).trans
    (b.natural u (Arrow.ident n) trivial).symm)

end

end Bisimplex
end WeakUnits.Theta
