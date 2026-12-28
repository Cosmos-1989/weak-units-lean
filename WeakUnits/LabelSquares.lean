module
public import WeakUnits.CoherentLabelActions

@[expose] public section

/-! # Transporting comparison homotopies along strictly natural maps of labels -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Disks (globes)
open PureSite (incl down includeStrict)
open Basis (asHom)
noncomputable section
variable {n : Nat} {P Q : Positive.Space (site n)}
    {A : Marking (globes n) P} {D : Marking (globes n) Q}
    {T U : Pre (theta n)}

universe u
variable {K L : Tamsamani.Space.{u} 0} {a : Tamsamani.Hom K L}
    {R S R' S' : Pasting.Simp}

abbrev Square (a : Tamsamani.Hom K L) (f : Tamsamani.Hom K (asSpace R))
    (g : Tamsamani.Hom L (asSpace S)) (b : Pasting.Map R S) :=
  Homotopic (a.comp g) (f.comp (asHom b))

theorem descend {f : Tamsamani.Hom K (asSpace R)} {g : Tamsamani.Hom L (asSpace S)}
    {b : Pasting.Map R S} {c : Pasting.Map R' S'} (h : Square a f g b)
    (r : Pasting.Map R R') (s : Pasting.Map S S') (e : b.thenMap s = r.thenMap c) :
    Square a (f.comp (asHom r)) (g.comp (asHom s)) c := by
  have w : Homotopic (a.comp (g.comp (asHom s))) (f.comp (asHom (b.thenMap s))) :=
    h.post (asHom s)
  rw [e] at w
  exact w

open Realization (realize project)
open Disks (comparison rectMarks moved)

theorem before (b : Marking.Hom A D)
    {f : Tamsamani.Hom K (asSpace ((realize D).maps T))}
    {g : Tamsamani.Hom L (asSpace ((realize A).maps T))}
    (h : Square a f g ((Realization.send b).into T)) :
    Square a (valid D T f) (valid A T g) (b.pre T) ∧
    Square a (positive D T f) (positive A T g) (b.before T) ∧
    Square a (pureSite D T f) (pureSite A T g)
      ((pullPure b).before (T.pull (PureSite.incl n).toFun)) ∧
    Square a (rectangles D T f) (rectangles A T g)
      ((moved b).before (T.pull (Rect.rho n).toFun)) := by
  have v := descend h _ _ (Realization.on_source b T)
  have p := descend v _ _ (include_before b T)
  exact ⟨v,p,descend p _ _ (down_before b T),descend v _ _ (Disks.input b T)⟩

theorem after (b : Transform T U)
    {f : Tamsamani.Hom K (asSpace ((realize A).maps T))}
    {g : Tamsamani.Hom L (asSpace ((realize A).maps U))}
    (h : Square a f g (b.out (realize A))) :
    Square a (valid A T f) (valid A U g) (A.post b) ∧
    Square a (positive A T f) (positive A U g) (A.after b) ∧
    Square a (pureSite A T f) (pureSite A U g)
      ((PureSite.marking A).after (b.pull (PureSite.incl n).toFun)) ∧
    Square a (rectangles A T f) (rectangles A U g)
      ((rectMarks A).after (b.pull (Rect.rho n).toFun)) := by
  have v := descend h _ _ (Realization.on_target A b)
  have p := descend v _ _ (include_after A b)
  exact ⟨v,p,descend p _ _ (down_after A b),descend v _ _ (Disks.target A b)⟩

end
end WeakUnits.Rezk.Kan.Enriched.Labels
