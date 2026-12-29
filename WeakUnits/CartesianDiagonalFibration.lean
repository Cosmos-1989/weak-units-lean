module
public import WeakUnits.ExtendLocalChart
public import WeakUnits.ArbitraryHornCriterion

@[expose] public section

/-! # The diagonal of a cartesian injective family is a Kan fibration over every base -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {q : Transform X (base S)}

theorem row_fills (k : Injective q) (c : Cartesian q) (m : Nat) : Horn.Fills (rowMap q m) := by
  intro n j p r a b e
  let x : S.obj n := b.val (Arrow.ident _) trivial
  let s := label (Pasting.full (simplex n)).incl (simplex m)
  let i : Below (Horn.horn n j) (Pasting.full _) := Horn.includeHorn n j
  have bot {l} (u : Arrow l n) : b.val u trivial = S.act u x :=
    b.natural u (Arrow.ident n) trivial
  have square : (spread a).thenMap q =
      ((enter i (simplex m)).thenMap s).thenMap (baseMap (shape x)) := by
    apply Transform.ext
    rintro l t ⟨⟨u,h⟩,v⟩
    exact ((q.val l).natural v (a.val u h)).trans ((val_eq e u h).trans (bot u))
  obtain ⟨t,l,y⟩ := extend_chart k c x i (Horn.anodyne p r) (spread a) s square
  exact ⟨collect t,(congrArg collect l).trans (collect_spread a),
    PartialMap.ext fun u h =>
      (SmallObject.apply_eq y (⟨u,h⟩,Arrow.ident m)).trans (bot u).symm⟩

theorem row_fibration (k : Injective q) (c : Cartesian q) (m : Nat) :
    KanFibration (rowMap q m) :=
  Horn.Classifier.arbitrary (row_fills k c m)

theorem total_fibration (k : Injective q) (c : Cartesian q) : KanFibration (total q) :=
  Horn.Classifier.arbitrary (diagonal_fills k (row_fills k c))

end Total
end
end WeakUnits.Theta.Bisimplex
