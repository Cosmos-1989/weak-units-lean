module
public import WeakUnits.PositiveProducts

@[expose] public section

/-! # Closure of selected diagrams under all positive maps -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family
namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    {x y : (theta n).Obj} {X Y : Shape (theta n)}

open Interval.Enriched
variable {t : (F.nerve a).obj Y} (p : M.View G a t)

theorem adjacent (p : M.View G a t) (v : Pick x Y) (i : Fin Y.len)
    (h : (site n).has (v i)) :
    M.Section G (p.node i.val (Nat.le_of_lt i.isLt)) (p.node (i.val+1) i.isLt) (x := x)
      (entry (K := F.nerve a) t v i.val (i.val+1) (Nat.le_succ _) i.isLt) := by
  erw [entry_edge,Strip.on_edge]
  exact M.pull G _ h (p.slot i)

theorem interval (hd : d < 4) (p : M.View G a t) (v : Pick x Y)
    (i j : Nat) (u : i < j) (w : j ≤ Y.len)
    (h : ∀ k : Fin Y.len, i ≤ k.val → k.val < j → (site n).has (v k)) :
    M.Section G (p.node i (Nat.le_trans (Nat.le_of_lt u) w)) (p.node j w) (x := x)
      (entry (K := F.nerve a) t v i j (Nat.le_of_lt u) w) := by
  induction u with
  | refl => exact M.adjacent G p v ⟨i,w⟩ (h _ (Nat.le_refl _) (Nat.lt_succ_self _))
  | @step j r ih =>
    have g := ih (Nat.le_of_lt w) (fun k a b => h k a (Nat.lt_succ_of_lt b))
    have l := M.adjacent G p v ⟨j,w⟩ (h _ (Nat.le_of_lt r) (Nat.lt_succ_self _))
    have e := M.join G hd g l
    erw [entry_product (F.spine_at a) t v i j (j+1) (Nat.le_of_lt r) (Nat.le_succ _) w] at e
    exact e

noncomputable def pullView (hd : d < 4) (f : Hom X Y) (h : (site n).step.has f)
    (p : M.View G a t) : M.View G a (X := X) ((F.nerve a).res f t) where
  node j hj := p.node _ (f.outer.bound j hj)
  vertex j hj := ((F.nerve a).comp (Strings.vertex X j hj) f t).trans
    ((congrArg (fun g => (F.nerve a).res g t) (vertex_mul f j hj)).trans (p.vertex _ _))
  slot j := by
    let T := category (F.spine_at a) (Collapse.thetaClosed n).connected
    have g := ((F.nerve a).comp (column X j) f t).trans
      (congrArg (fun z => (F.nerve a).res z t) (column_mul T f j))
    erw [g]
    apply M.interval G hd p (T.pick f j) _ _ (h.1.step j)
    intro k u w
    rw [T.picked f (i := j) ⟨u,w⟩]
    exact h.2 _ _ _

noncomputable def select (hd : d < 4) : Grids F where
  has := fun {a x} t => Nonempty (M.View G a (X := x) t)
  res f _ h v := v.elim fun p => ⟨M.pullView G hd f h p⟩
  mul f _ _ v w := v.elim fun p => w.elim fun q => ⟨M.productView G f p q⟩

end Mark
end Family
end WeakUnits.Cells
