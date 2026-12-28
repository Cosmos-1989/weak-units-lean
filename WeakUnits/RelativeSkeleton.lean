module
public import WeakUnits.Cobase
public import WeakUnits.RightKan
public import WeakUnits.FixedNatural

@[expose] public section

/-! # Gluing all lower sections to a subdiagram over a split reduction -/

namespace WeakUnits.Theta.Basis
open Site SmallObject
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {A B X Y Z : Pre C} {x : C.Obj} {n : Nat}

def lower (H : Reduction C D) (A : Pre C) := (A.pull H.i).pull H.r

def cap (H : Reduction C D) (A : Pre C) : Transform (lower H A) A where
  val x := A.act (H.projection x)
  natural := by
    intro x y n f t
    exact (A.comp _ (H.i.map (H.r.map f)) t).trans
      ((congrArg (fun g => (A.act g).app t) (H.projection_natural f).symm).trans
        (A.comp _ _ t).symm)

def restrictMap (H : Reduction C D) (u : Transform A B) :
    Transform (lower H A) (lower H B) := H.push (u.pull H.i)

theorem cap_square (H : Reduction C D) (u : Transform A B) :
    (restrictMap H u).thenMap (cap H B) = (cap H A).thenMap u :=
  Transform.ext fun x _ t => (u.natural (H.projection x) t).symm

def union (H : Reduction C D) (u : Transform A B) :=
  Cobase.obj (restrictMap H u) (cap H A)

def join (H : Reduction C D) (u : Transform A B) : Transform (union H u) B :=
  Cobase.glue _ _ _ _ (cap_square H u)

theorem cap_mono (b : Basis d H) (B : Pre C) : Mono (cap H B) := by
  intro x n
  obtain ⟨s,h⟩ := b.split x
  have l : Function.LeftInverse (@(B.act s).app n) (@(B.act (H.projection x)).app n) :=
    fun t => (B.comp _ _ t).trans
      ((congrArg (fun g => (B.act g).app t) h).trans (B.ident t))
  exact l.injective

theorem intersection (b : Basis d H) {u : Transform A B} (m : Mono u)
    (t : ((lower H B).obj x).obj n) (a : (A.obj x).obj n)
    (e : ((cap H B).val x).app t = (u.val x).app a) :
    Cobase.west (restrictMap H u) (cap H A) t = Cobase.east (restrictMap H u) (cap H A) a := by
  obtain ⟨s,h⟩ := b.split x
  let p : ((lower H A).obj x).obj n := (A.act s).app a
  have v : ((restrictMap H u).val x).app p = t :=
    (u.natural s a).trans ((congrArg (B.act s).app e.symm).trans
      ((B.comp s (H.projection x) t).trans
        ((congrArg (fun g => (B.act g).app t) h).trans (B.ident t))))
  have w : ((cap H A).val x).app p = a :=
    m x n ((u.natural (H.projection x) p).trans
      ((congrArg ((cap H B).val x).app v).trans e))
  exact (congrArg (Cobase.west _ _) v.symm).trans ((Cobase.eqn _ _ p).trans
    (congrArg (Cobase.east _ _) w))

theorem join_mono (b : Basis d H) {u : Transform A B} (m : Mono u) : Mono (join H u) := by
  intro x n p q
  refine Quot.inductionOn p ?_
  rintro (t|a) <;> refine Quot.inductionOn q ?_ <;> rintro (s|c) e
  · exact congrArg (Cobase.west _ _) (cap_mono b B x n e)
  · exact intersection b m t c e
  · exact (intersection b m s a e.symm).symm
  · exact congrArg (Cobase.east _ _) (m x n e)

end
end WeakUnits.Theta.Basis
