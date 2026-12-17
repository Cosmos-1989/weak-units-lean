module
public import WeakUnits.PlanarPasting

@[expose] public section

/-! # Changing the monoidal category of labels, naturally in Θ₂ -/
namespace WeakUnits.Rewriting.Algebra.Hom
open Theta Interval Stack
variable {E : Type} {A B : Algebra E} {m n : Nat} (F : Hom A B)
    {X Y : Stack.Board}

def string (p : Chain A.vertical n) : Chain B.vertical n where
  part i j a b := F.app (p.part i j a b)
  idle i h := by
    let t := p.part i i (Nat.le_refl _) h
    have g : t = A.id (A.src t) := p.idle _ _
    change F.app t = B.id (B.src (F.app t))
    rw [F.src,← F.unit,← g]
  join i j k a b c := by
    have g := p.join i j k a b c
    exact ⟨(F.dst _).trans (g.1.trans (F.src _).symm),
      (F.seq _ _ g.1).symm.trans (congrArg F.app g.2)⟩

def panel (p : Label A.stack X) : Label B.stack X where
  obj _ _ := ()
  col i := F.string (p.string i)
  src _ := rfl
  dst _ := rfl

theorem tile (p : Label A.stack X) (i : Place X) :
    (F.panel p).tile i = F.app (p.tile i) := rfl

theorem runs {p : Chain A.row n} {q : Chain B.row n}
    (e : ∀ i, q.edge i = F.app (p.edge i)) (i j a b) :
    q.part i j a b = F.app (p.part i j a b) := by
  induction a with
  | refl =>
    have u : q.part i i _ b = B.id [] := q.idle _ _
    have v : p.part i i _ b = A.id [] := p.idle _ _
    rw [u,v,F.unit]
  | @step j h ih =>
    rw [← (p.join i j (j+1) h (Nat.le_succ _) b).2,
      ← (q.join i j (j+1) h (Nat.le_succ _) b).2]
    exact (congr (congrArg B.tensor (ih (Nat.le_of_lt b))) (e ⟨j,b⟩)).trans (F.tensor _ _).symm

theorem base (p : Label A.stack X) (i j a b) :
    (F.panel p).base.part i j a b = F.app (p.base.part i j a b) := by
  apply F.runs
  intro k
  rw [Label.base_edge,Label.base_edge]
  rfl

theorem total (p : Label A.stack X) :
    (F.panel p).base.total = F.app p.base.total := F.base p _ _ _ _

theorem natural (p : Label A.stack Y) (f : Theta.Hom X Y) :
    (F.panel p).pull f = F.panel (p.pull f) := by
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  apply Chain.ext
  intro a b l t
  change ((Label.pull f (F.panel p)).string i).part a b l t =
    F.app (((p.pull f).string i).part a b l t)
  rw [Label.slice_outer,Label.slice_outer]
  simp only [Chain.edge,Chain.res]
  apply F.runs
  intro j
  erw [Label.slice_edge,Label.slice_edge]
  rfl

theorem injective (inj : Function.Injective F.app) :
    Function.Injective (F.panel (X := X)) := by
  intro p q h
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  exact Chain.ext fun a b l t => inj
    (congrArg (fun r : Label B.stack X => (r.string i).part a b l t) h)

end WeakUnits.Rewriting.Algebra.Hom
