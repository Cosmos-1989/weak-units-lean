module
public import WeakUnits.DisplayedIdentity

@[expose] public section

/-! # Induction over the actual hom displays of a labelled family -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

open Outer (ob arr dom cod one)
open Unital.Change (chosen obj forget atV)
open Disks (globes)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)}

open Pasting.Degeneracy (Full)
open Outer (CompleteFamily CompleteSegal)
open Boundary (under)
variable {X : Pre (theta (n+1))} {Z : Simp} {R : Boundary (restrict (site (n+1)) X) Z}
    (v : Values (M.select G h) X)

variable {M G h v p} (ds : Display R v p) (cf : CompleteFamily R)

def ValueTest {n : Nat} {F : Family S n} {G : Grids F}
    {X : Pre (theta n)} (v : Values G X) (D : ∀ a, Marking (globes n) (G.diagrams a)) :=
  ∀ a (j : Fin n) t, (D a).has j t → Boundary.Marked X j (v.val t.val t.property)

variable (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a))

theorem valueTest_next (b : ValueTest v D) :
    ValueTest (M.down G h v) (M.nextMarks G h D) :=
  fun e j t g => b e.wall j.succ (M.suspendGrid G h e t) g

include ds cf in
theorem step_display (a : ValueTest v D) (k : ∀ a, CompleteSegal (T a))
    (w : M.HasPoints G h p) (u : M.RepresentsUnits G h p D)
    (z : Assembly.stable (M.nextMarks G h D) (M.nextMap G h v)) : Assembly.stable D p :=
  M.step G h p _ D _ (fibres ds cf) k (ds.valid cf D a) w u (M.upwards G h D) z

variable {L : Layer A.next} (N : Mark M.inside L)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))

def StrictlyFull := ∀ {a} (x y : A.X a) (f : (arr X).obj 0),
    (dom X).app f = M.tip G h v x → (cod X).app f = M.tip G h v y →
    ∃ t : Cells.Hom L x y, M.lab G h N v w t = f

theorem lower_points {m : Nat} {F : Family S (m+1+1)} (M : Mark F A)
    (h : d < 4) (N : Mark M.inside L) {X : Pre (theta (m+1+1))}
    (J : Grids N.inside) (k : d+1 < 4)
    (v : Values (M.select (N.select J k) h) X)
    (o : StrictlyFull (M := M) (G := N.select J k) (h := h) (v := v) N (N.point J k)) :
    N.HasPoints J k (M.nextMap (N.select J k) h v) := by
  intro b t
  obtain ⟨s,f⟩ := o b.src b.tgt t.val
    (t.property.1.trans ((ob X).constant_zero _)) (t.property.2.trans ((ob X).constant_zero _))
  refine ⟨s,Subtype.ext ?_⟩
  exact ((arr X).constant_zero _).trans f

end Mark
end
end Family
end WeakUnits.Cells
