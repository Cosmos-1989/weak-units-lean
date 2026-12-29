module
public import WeakUnits.LiftNaturality

@[expose] public section

/-! # The two comparison functors preserve equivalences on all fibres -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {p : Map E S} {r : Map A B} {q : Transform X (base S)} {t : Transform Y (base B)}

def onFibre (f : Map E A) (u : Map S B) (e : f.thenMap r = p.thenMap u) (x : S.obj 0) :=
  Over.map p r (f := f) (g := u) (fun y => congrArg (fun a => Map.app a y) e) (x := x) rfl

def onSimplex (a : Transform X Y) (u : Map S B) (e : a.thenMap t = q.thenMap (baseMap u))
    (x : S.obj n) :=
  Over.map (q.val n) (t.val n) (f := a.val n) (g := (baseMap u).val n)
    (fun y => SmallObject.apply_eq e y) (x := x) rfl

def toDiagonal (q : Transform X (base S)) (z : S.obj 0) :
    Map (stalk q z) (Arc.fibre (total q) z).toSimp :=
  (fixedPoint q z).to.thenMap (Constant.embed (Constant.fixed q z))

theorem toDiagonal_equiv (k : Injective q) (c : Cartesian q) (z : S.obj 0) :
    HEquiv (toDiagonal q z) :=
  (HEquiv.of_iso (fixedPoint q z)).comp
    (Constant.on_fixed k (total_fibration k c) (fun m => c m 0) z)

theorem diag_iff (k : Injective q) (c : Cartesian q) (l : Injective t) (d : Cartesian t)
    (a : Transform X Y) (u : Map S B) (e : a.thenMap t = q.thenMap (baseMap u))
    (z : S.obj 0) :
    HEquiv (onFibre _ _ (total_over a u e) z) ↔ HEquiv (onSimplex a u e z) := by
  have w : (toDiagonal q z).thenMap (onFibre _ _ (total_over a u e) z) =
      (onSimplex a u e z).thenMap (toDiagonal t (u.app z)) :=
    Map.ext fun y => Subtype.ext (a.natural (Arrow.drop _) y.val)
  have i := toDiagonal_equiv k c z
  have j := toDiagonal_equiv l d (u.app z)
  exact ⟨fun h => HEquiv.cancel_right j (w ▸ i.comp h),
    fun h => HEquiv.cancel_left i (w.symm ▸ h.comp j)⟩

theorem lift_iff (f : Map E A) (u : Map S B) (e : f.thenMap r = p.thenMap u) (z : S.obj 0) :
    HEquiv (onSimplex _ _ (lift_over f u e) z) ↔ HEquiv (onFibre f u e z) := by
  have i := HEquiv.of_iso (liftedPoint p z)
  have j := HEquiv.of_iso (liftedPoint r (u.app z))
  exact ⟨fun h => HEquiv.cancel_left i (h.comp j),fun h => HEquiv.cancel_right j (i.comp h)⟩

theorem eval_fibre (p : Map E S) (k : KanFibration p) (z : S.obj 0) :
    HEquiv (onFibre (p := total (project p)) (r := p) (eval p) (identity S) (eval_over p) z) := by
  have i := toDiagonal_equiv (project_injective k) (project_cartesian k) z
  exact HEquiv.cancel_left i (HEquiv.of_iso (liftedPoint p z))

end Total
end
end WeakUnits.Theta.Bisimplex
