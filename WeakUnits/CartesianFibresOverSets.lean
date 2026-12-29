module
public import WeakUnits.LiftedSimplicesCartesian
public import WeakUnits.DiscreteRestriction
public import WeakUnits.TruncatedEquivalence
public import WeakUnits.IndexedCoproducts

@[expose] public section

/-! # Simplex operators give homotopy equivalences of the actual fibres -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

theorem base_fibrant (S : Simp) : InjectiveFibrant (base S) :=
  DiscreteTarget.fibrant (C := delta) ⟨S.obj,S.act,S.ident,S.comp⟩

variable {q : Transform X (base S)}

theorem source_fibrant (h : Injective q) : InjectiveFibrant X := by
  intro A B i m w a
  obtain ⟨b,e⟩ := base_fibrant S i m w (a.thenMap q)
  obtain ⟨c,l,_⟩ := h i m w a b e.symm
  exact ⟨c,l⟩

abbrev stalk (q : Transform X (base S)) {n} (x : S.obj n) :=
  (Arc.fibre (q.val n) x).toSimp

theorem stalk_kan (h : Injective q) (x : S.obj n) : KanObject (stalk q x) :=
  Over.kan _ (KanObject.to_discrete (object_kan (source_fibrant h) n) (q.val n)) x

def restrict (q : Transform X (base S)) (u : Arrow m n) {x : S.obj n} {y : S.obj m}
    (e : S.act u x = y) : Map (stalk q x) (stalk q y) :=
  Over.map _ _ (f := X.act u) (g := (base S).act u) (q.natural u) e

theorem at_point (c : Cartesian q) (i : Fin (n+1)) {x : S.obj n} {y : S.obj 0}
    (e : S.act (Arrow.pick i) x = y) : TrivialFibration (restrict q (Arrow.pick i) e) :=
  Over.trivial _ _ (f := X.act (Arrow.pick i)) (g := (base S).act (Arrow.pick i))
    (q.natural _) e (c n i)

theorem restriction_equiv (c : Cartesian q) (u : Arrow m n) {x : S.obj n} {y : S.obj m}
    (e : S.act u x = y) : HEquiv (restrict q u e) := by
  let i : Fin (n+1) := ⟨u.first,Nat.lt_succ_of_le (u.bound _ (Nat.zero_le _))⟩
  let v : Arrow 0 m := Arrow.pick 0
  have b : S.act v y = S.act (Arrow.pick i) x := (congrArg (S.act v) e.symm).trans (S.comp v u x)
  refine HEquiv.cancel_right (.of_trivial (at_point c 0 b)) ?_
  have d : (restrict q u e).thenMap (restrict q v b) =
      restrict q (Arrow.pick i) (x := x) rfl :=
    Map.ext fun z => Subtype.ext (X.comp v u z.val)
  rw [d]
  exact .of_trivial (at_point c i rfl)

end Total
end
end WeakUnits.Theta.Bisimplex
