module
public import WeakUnits.WeakComponents
public import WeakUnits.FoldedRetracts

@[expose] public section

/-! # Weak equivalences on selected components with a compatible choice on the complement -/
namespace WeakUnits.Pasting
noncomputable section
variable {A B X Y : Simp} {f : Map X Y} {g : Map A B} {S : Sub X} {T : Sub Y} {n m : Nat}

open Functions (pre)

theorem KanTest.retract (i : Map X A) (j : Map Y B) (r : Map A X) (s : Map B Y)
    (l : i.thenMap r = identity X) (m : j.thenMap s = identity Y)
    (u : i.thenMap g = f.thenMap j) (v : r.thenMap f = g.thenMap s)
    (w : KanTest g) : KanTest f := by
  intro K k
  exact Theta.Positive.Rect.Multi.retract_equiv (b := pre g K) (pre s K) (pre r K) (pre j K) (pre i K)
    (congrArg (fun q => pre q K) m) (congrArg (fun q => pre q K) l)
    (congrArg (fun q => pre q K) v.symm) (congrArg (fun q => pre q K) u.symm) (w k)

namespace ComponentsOf

open Classical in
def chooseOn (c : Closed S) (p : Map X S.toSimp) : Map X S.toSimp where
  app x := if h : S.has x then ⟨x,h⟩ else p.app x
  natural u x := by
    by_cases h : S.has x
    · erw [dite_eq_left h,dite_eq_left (S.stable u h)]
      rfl
    · have a : ¬S.has (X.act u x) := fun b => h (c (X.quotient.natural u x) b)
      erw [dite_eq_right h,dite_eq_right a]
      exact p.natural u x

theorem choose_incl (c : Closed S) (p : Map X S.toSimp) :
    S.incl.thenMap (chooseOn c p) = identity S.toSimp :=
  Map.ext fun x => dite_eq_left x.property

theorem weak_cut (w : KanTest f) (c : Closed S) (d : Closed T)
    (h : ∀ {n} (x : X.obj n), T.has (f.app x) ↔ S.has x)
    (p : Map X S.toSimp) (q : Map Y T.toSimp)
    (e : ∀ {n} (x : X.obj n), f.app (p.app x).val = (q.app (f.app x)).val) :
    KanTest (cut f (S := S) (T := T) (fun u => (h _).mpr u)) := by
  refine KanTest.retract S.incl T.incl (chooseOn c p) (chooseOn d q)
    (choose_incl c p) (choose_incl d q) rfl ?_ w
  apply Map.ext
  intro n x
  apply Subtype.ext
  change f.app ((chooseOn c p).app x).val = ((chooseOn d q).app (f.app x)).val
  unfold chooseOn
  dsimp
  by_cases a : S.has x
  · erw [dite_eq_left a,dite_eq_left ((h _).mpr a)]
  · erw [dite_eq_right a,dite_eq_right (fun t => a ((h _).mp t))]
    exact e x

end ComponentsOf

end
end WeakUnits.Pasting
