module
public import WeakUnits.RepeatedBoundaries

@[expose] public section

/-! # Arrow tests give natural extension with a variable base and prescribed boundary -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Pasting.Fillers
open Pasting (Map Simp Arrow PartialMap Sub HEquiv)
variable {J : Category.{0,0}} {C : Cat}
    {L M : Source J C} {T : Target J C} {X Y K : Simp} {U : Sub K}
theorem natural_uniform (i : SourceMap L M) (top : PartialMap U (maps M T))
    (h : Retractable T) (g : ∀ {a b} (j : J.Hom a b),
      Uniform (along (i.val b) (T.obj a)) (top.post (cross M T j))) :
    Uniform (project i T) top := by
  intro D W a b w e
  refine (natural_extension i a b h e ?_).1
  intro x y f
  have u : Uniform (along (i.val y) (T.obj x)) (a.post (cross M T f)) :=
    Uniform.iterate (g f) _
    (fun t s r => congrArg (cross M T f).app (w t s r))
  have v : (a.post (cross M T f)).post (along (i.val y) (T.obj x)) =
      (b.post (cross L T f)).restr (inc _) :=
    PartialMap.ext fun z r => congrArg (cross L T f).app (Pasting.val_eq e z r)
  rw [fibre_eq]
  intro D S
  exact acyclic v (Uniform.extends u) S

end WeakUnits.Theta.Indexed
