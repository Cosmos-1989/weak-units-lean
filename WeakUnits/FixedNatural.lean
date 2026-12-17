module
public import WeakUnits.AssignedTheorem

@[expose] public section

/-! # Naturality of the fixed-boundary span -/
namespace WeakUnits.Theta
open Site
variable {C D : Cat} {S : Support C} {d : Height S}
    {X Y Z P Q R : Pre C} {K L : SetPre C}

def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩

def Transform.pull (f : Transform X Y) (i : Fun D C) : Transform (X.pull i) (Y.pull i) where
  val x := f.val (i.obj x)
  natural g := f.natural (i.map g)

namespace Height
variable (d : Height S) {a : Transform P X} {b : Transform Q Y} {c : Transform R Z}
    (u : Transform P Q) (v : Transform X Y) (e : a.thenMap v = u.thenMap b)

noncomputable def change (e : a.thenMap v = u.thenMap b) :
    Transform (d.fixed a) (d.fixed b) := by
  refine pullback.lift _ _ ((d.forget a).thenMap v)
    ((d.skeleton a).thenMap (d.map u)) ?_
  apply Transform.ext
  intro x n t
  have g := congrArg (fun p : Transform P Y => ((d.map p).val x).app (Pair.right t)) e
  exact (congrArg (fun q : Transform X (d.right Y) => (q.val x).app (Pair.left t))
    (d.unit_natural v).symm).trans
      ((congrArg ((d.map v).val x).app (Pair.agree t)).trans g)

theorem change_left : (d.change u v e).thenMap (d.fixed b).toPi =
    (d.fixed a).toPi.thenMap (d.change u v e).pi.const := (Transform.pi_square _).symm

theorem change_right : (d.change u v e).thenMap (d.forget b) = (d.forget a).thenMap v := rfl

theorem change_lower : (d.change u v e).thenMap (d.skeleton b) = (d.skeleton a).thenMap (d.map u) :=
  rfl

theorem change_lift : (d.lift a).thenMap (d.change u v e) = u.thenMap (d.lift b) := by
  apply Transform.ext
  intro x n t
  exact Pair.ext (congrArg (fun f => (Transform.val f x).app t) e)
    (congrArg (fun f => (Transform.val f x).app t) (d.unit_natural u))

theorem change_identity (a : Transform P X) :
    d.change (a := a) (b := a) (Transform.id _) (Transform.id _) rfl =
      Transform.id (d.fixed a) := rfl

theorem change_comp (u' : Transform Q R) (v' : Transform Y Z)
    (e' : b.thenMap v' = u'.thenMap c) (e'' : a.thenMap (v.thenMap v') =
      (u.thenMap u').thenMap c) :
    (d.change u v e).thenMap (d.change u' v' e') =
      d.change (u.thenMap u') (v.thenMap v') e'' := rfl

end Height

theorem Reduction.extend_square (H : Reduction C D) {F G : Pre D}
    {a : Transform F (X.pull H.i)} {b : Transform G (Y.pull H.i)}
    (u : Transform F G) (v : Transform X Y) (e : a.thenMap (v.pull H.i) = u.thenMap b) :
    (H.extend a).thenMap v = (H.push u).thenMap (H.extend b) := by
  apply Transform.ext
  intro x n t
  exact (v.natural (H.projection x) _).trans (congrArg (Y.act (H.projection x)).app
    (congrArg (fun f : Transform F (Y.pull H.i) => (f.val (H.r.obj x)).app t) e))

variable {n : Nat} {M N : SetPre (theta n)} {T U : Pre (theta (n+1))}
    {a : Transform M.const (T.pull (Reduction.top n).i)}
    {b : Transform N.const (U.pull (Reduction.top n).i)}
    (g : NatMap M N) (f : Transform T U)
    (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b)

noncomputable def assignedChange (e : a.thenMap (f.pull (Reduction.top n).i) = g.const.thenMap b) :
    Transform (assigned a) (assigned b) :=
  (height _).change _ _ ((Reduction.top n).extend_square g.const f e)

theorem assigned_natural :
    (assignedChange g f e).thenMap (assigned b).toPi =
      (assigned a).toPi.thenMap (assignedChange g f e).pi.const ∧
    (assignedChange g f e).thenMap (assignedMap b) = (assignedMap a).thenMap f ∧
    (assignedLower a).to.seq ((assignedChange g f e).pi.pull (Reduction.top n).i) =
      g.seq (assignedLower b).to := by
  refine ⟨(Transform.pi_square _).symm,rfl,NatMap.ext ?_⟩
  intro x t
  let H := Reduction.top n
  let y := H.i.obj x
  let d := height (n+1)
  let q := d.lift (H.extend a)
  let s : M.obj (H.r.obj y) := M.res (H.counit x) t
  let h := H.extend_square g.const f e
  have w := (assignedChange g f e).pi_square
  have u := congrArg (fun r : Transform (assigned a) (assigned b).pi.const =>
    (r.val y).app ((q.val y).app (m := 0) s)) w
  refine u.trans ?_
  have j := congrArg (fun r : Transform (M.const.pull H.r) (assigned b) =>
    (r.val y).app (m := 0) s) (d.change_lift _ _ h)
  exact (congrArg ((assigned b).toPi.val y).app j).trans (congrArg
    (d.lower (K := N.pull H.r) (H.extend b)).app (g.natural (H.counit x) t))

end WeakUnits.Theta
