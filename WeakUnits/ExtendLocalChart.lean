module
public import WeakUnits.PanelComparison

@[expose] public section

/-! # Extension over a labelled simplex with arbitrary vertical parameters -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {q : Transform X (base S)} {U V : Pasting.Sub A}

theorem extend_chart (k : Injective q) (c : Cartesian q) (x : S.obj n) (i : Below U V)
    (w : Vertical.Anodyne (inside U V)) (a : Transform (panel U.toSimp L) X)
    (b : Transform (panel V.toSimp L) (base (simplex n)))
    (e : a.thenMap q = ((enter i L).thenMap b).thenMap (baseMap (shape x))) :
    ∃ t : Transform (panel V.toSimp L) X, (enter i L).thenMap t = a ∧
      t.thenMap q = b.thenMap (baseMap (shape x)) := by
  let u := (enter i L).thenMap b
  let z := pullback.lift (baseMap (shape x)) q u a e.symm
  obtain ⟨v,g,l,r,h⟩ := local_comparison k c x
  have left : (z.thenMap v).thenMap (Pre.fst _ _) = u :=
    congrArg (fun s => z.thenMap s) l
  obtain ⟨d,f,p⟩ := extend_panel (stalk_kan k x) i w (z.thenMap v) b left
  have t : Positive.Related ((enter i L).thenMap (d.thenMap g)) a := by
    change Positive.Related (((enter i L).thenMap d).thenMap g) a
    rw [f]
    exact h.pre z
  obtain ⟨j,m,s⟩ := adjust q (source_fibrant k) (enter_mono i L) (d.thenMap g) t
  refine ⟨j,m,s.trans ?_⟩
  exact (congrArg (fun g => d.thenMap g) r).trans
    (congrArg (fun b => b.thenMap (baseMap (shape x))) p)

def spread (a : PartialMap U (row X m)) : Transform (panel U.toSimp (simplex m)) X where
  val b :=
    { app := fun t => (X.obj b).act t.2 (a.val t.1.val t.1.property)
      natural := fun u t => ((X.obj b).comp u t.2 _).symm }
  natural u t := (congrArg ((X.obj _).act t.2) (a.natural u t.1.val t.1.property)).trans
    ((X.act u).natural t.2 _).symm

def collect (a : Transform (panel U.toSimp (simplex m)) X) : PartialMap U (row X m) where
  val u h := (a.val _).app (⟨u,h⟩,Arrow.ident _)
  natural v u h := a.natural v (⟨u,h⟩,Arrow.ident _)

theorem collect_spread (a : PartialMap U (row X m)) : collect (spread a) = a :=
  PartialMap.ext fun _ _ => (X.obj _).ident _

end Total
end
end WeakUnits.Theta.Bisimplex
