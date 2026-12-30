module
public import WeakUnits.RowModelBijection
public import WeakUnits.RowModelTuples
public import WeakUnits.RealizedProduct

@[expose] public section

/-! # The represented tuple is a categorical product of the represented factors -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
open Assembly (productMarks)
open Assembly.Product (projection)
variable {I : Type} {E : I → Space (site n)} {D : ∀ i, Marking (globes n) (E i)}
    (X : ModelFor (productMarks D)) (Y : ∀ i, ModelFor (D i)) {U : Model n}
def gather (f : ∀ i, Marking.Hom A (D i)) : Marking.Hom A (productMarks D) where
  map := {
    val := fun t => ⟨fun u i => ((f i).map.val t).app u,fun v u =>
      funext fun i => ((f i).map.val t).natural v u⟩
    natural := fun g h u => funext fun i => (f i).map.natural g h u }
  keep k t h i := (f i).keep k t h

def project (i : I) : Arrow X.obj (Y i).obj := map X (Y i) (projection D i)

def collect (f : ∀ i, Arrow U (Y i).obj) : Arrow U X.obj :=
  map (own U) X (gather (fun i => read (own U) (Y i) (f i)))

theorem collect_project (f : ∀ i, Arrow U (Y i).obj) (i : I) :
    (collect X Y f).seq (project X Y i) = f i := by
  apply read_inj (own U) (Y i)
  exact (read_comp (own U) X (Y i) (collect X Y f) (project X Y i)).trans
    (congr (congrArg Marking.Hom.seq
      (read_map (own U) X (gather (fun j => read (own U) (Y j) (f j)))))
        (read_map X (Y i) (projection D i)))

theorem joint (p q : Arrow U X.obj) (e : ∀ i, p.seq (project X Y i) = q.seq (project X Y i)) :
    p = q := by
  apply read_inj (own U) X
  apply Marking.Hom.ext
  apply Mor.ext
  intro t k v
  funext i
  have eq (z : Arrow U X.obj) :
      read (own U) (Y i) (z.seq (project X Y i)) = (read (own U) X z).seq (projection D i) :=
    (read_comp (own U) X (Y i) z _).trans
      (congrArg ((read (own U) X z).seq) (read_map X (Y i) (projection D i)))
  have h := (eq p).symm.trans ((congrArg (read (own U) (Y i)) (e i)).trans (eq q))
  exact congrArg (fun u : Marking.Hom (Decoding.weakUnits U) (D i) =>
    (u.map.val t).app (m := k) v) h

end ModelFor
end
end WeakUnits.Cells.Native
