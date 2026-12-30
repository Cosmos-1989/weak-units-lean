module
public import WeakUnits.RetractableTargets

@[expose] public section

/-! # Existence and all relative extensions for diagrams over an arbitrary small category -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub HEquiv)
open Pasting.Fillers
variable {J : Category.{0,0}} {C : Cat}

/-- Using the empty subobject of K itself avoids a choice of a
distinguished simplex. Evaluation along the diagonal recovers the lift. -/
theorem witness_of_space {X Y K : Simp} {U : Sub K} {p : Map X Y} {l : PartialMap U X}
    {r : PartialMap (Pasting.full K) Y} (h : Acyclic (Pasting.Fillers.space p l r)) :
    ∃ q : PartialMap (Pasting.full K) X, q.restr (inc U) = l ∧ q.post p = r := by
  let W : Sub K := ⟨fun _ => False,fun _ _ e => e⟩
  obtain ⟨f,_⟩ := h W ⟨fun _ e => False.elim e,fun _ _ e => False.elim e⟩
  let q : PartialMap (Pasting.full K) X :=
    ⟨fun s _ => evaluate (f.app s) s,fun v s _ =>
      (congrArg (fun u => evaluate u (K.act v s)) (f.natural v s)).trans (evaluate_res _ _ _)⟩
  exact ⟨q,Pasting.PartialMap.ext fun s e => ((f.app s).property s (Arrow.ident _)).1 e,
    Pasting.PartialMap.ext fun s _ => ((f.app s).property s (Arrow.ident _)).2⟩

variable {L M : Source J C} {T : Target J C} {X Y K : Simp} {U : Sub K}

/-- The strict fibre written directly in each simplicial degree. -/
def fibre (p : Map X Y) (l : PartialMap U X) (r : PartialMap (Pasting.full K) Y) : Simp where
  obj n := {z : (Pasting.functions K X).obj n // (solutions p l r).has z}
  act a t := ⟨_,(solutions p l r).stable a t.property⟩
  ident t := Subtype.ext ((Pasting.functions K X).ident t.val)
  comp a b t := Subtype.ext ((Pasting.functions K X).comp a b t.val)

theorem fibre_eq (p : Map X Y) (l : PartialMap U X) (r : PartialMap (Pasting.full K) Y) :
    fibre p l r = Pasting.Fillers.space p l r := rfl

def ArrowTests (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) : Prop :=
  ∀ {a b} (j : J.Hom a b), Acyclic (fibre (along (i.val b) (T.obj a))
    (top.post (cross M T j)) (base.post (cross L T j)))

theorem arrow_tests_iff (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) :
    ArrowTests i top base ↔ Arrowwise i top base := Iff.rfl

/-- Lemma 12.1, the arrowwise-to-natural implication for the fixed square.
No finiteness condition on the diagram or monicity test on i is needed. -/
theorem natural_extension (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T)) (h : Retractable T)
    (e : top.post (project i T) = base.restr (inc U)) (g : ArrowTests i top base) :
    (∃ q : PartialMap (Pasting.full K) (maps M T),
      q.restr (inc U) = top ∧ q.post (project i T) = base) ∧
    Extensible (project i T) top base ∧ Acyclic (fibre (project i T) top base) := by
  obtain ⟨s⟩ := split_of_retractable h
  have v : Acyclic (Pasting.Fillers.space (project i T) top base) := natural_split i top base s e g
  exact ⟨witness_of_space v,extend_split i top base s g,v⟩

end WeakUnits.Theta.Indexed
