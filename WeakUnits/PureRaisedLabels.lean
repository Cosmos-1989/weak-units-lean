module
public import WeakUnits.PureRaisedFamilies
public import WeakUnits.NestedPaths

@[expose] public section

/-! # Labellings on the larger site and on the original height in every simplicial degree -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
variable {x y z : Shapes n} {X Y : SetPre (siteCat n)}
    {A B D : Part X} {T : Pre (siteCat (n+1))}

def evaluate (p : Label A ((Lower.restrict T).level k)) :
    ∀ {c} (s : Value X c), has A s → (T.level k).obj c
  | _, .tag _ t, h => p.val t h

def prolong (p : Label A ((Lower.restrict T).level k)) : Label (raise A) (T.level k) where
  val := evaluate p
  natural := by
    rintro c _ f ⟨y,t⟩ h
    obtain ⟨x,rfl⟩ := closed f
    obtain ⟨u,rfl⟩ := up_full f
    have w : (extend X).res (up u) (Value.tag y t) = Value.tag x (X.res u t) := act_tag u t
    exact (show ∀ (s : (extend X).obj (inc x)) (_ : s = Value.tag x (X.res u t))
      (r : (raise A).has s), evaluate p s r = (T.level k).res (up u) (p.val t h) from by
        rintro s rfl r
        exact p.natural u t h) _ w _

def restrict (e : EmptyEnd X) (p : Label (raise A) (T.level k)) :
    Label A ((Lower.restrict T).level k) where
  val := by
    rintro (_|x) t h
    · exact (e t).elim
    exact p.val (Value.tag x t) h
  natural := by
    rintro i (_|y) f t h
    · exact (e t).elim
    cases i with
    | none => cases f
    | some x =>
      exact (p.congr (s := Value.tag x (X.res f t)) (A.stable f h)
        ((raise A).stable (up (x := x) (y := y) f) (s := Value.tag y t) h)
        (act_tag (x := x) (y := y) (X := X) f t).symm).trans
        (p.natural (up (x := x) (y := y) f) (Value.tag y t) h)

def iso (e : EmptyEnd X) (A : Part X) (T : Pre (siteCat (n+1))) :
    Pasting.SimpIso (space A (Lower.restrict T)) (space (raise A) T) where
  to := ⟨prolong,by intro u v f p; apply Label.ext; rintro _ ⟨_,_⟩ _; rfl⟩
  inv := ⟨restrict e,by
    intro u v f p
    apply Label.ext
    rintro (_|x) t h
    · exact (e t).elim
    rfl⟩
  left := by
    intro k p
    apply Label.ext
    rintro (_|x) t h
    · exact (e t).elim
    rfl
  right := by
    intro k p
    apply Label.ext
    rintro _ ⟨_,_⟩ _
    rfl

end
end WeakUnits.Theta.Positive.PureSite.Extension
