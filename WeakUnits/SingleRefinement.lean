module
public import WeakUnits.DiagramSpan

@[expose] public section

/-! # Strict common refinements and equivalences of relative presentations -/

namespace WeakUnits.Ordinary
noncomputable section
variable {I J : Relative.{0,0}} {C D : Relative.{1,0}}
    {A B E : RelFun I C}

/-- All quantifiers include the possible marking on the small index. -/
def SingleRefinement (C : Relative.{1,0}) : Prop :=
  ∀ {I : Relative.{0,0}} {A B : RelFun I C}, Zigzag A B → DiagramSpan A B

theorem SingleRefinement.retract (h : SingleRefinement D)
    {F : RelFun C D} {G : RelFun D C} (e : F.follow G = RelFun.identity C) :
    SingleRefinement C := by
  intro I A B z
  exact DiagramSpan.descend e (h (z.post F))

theorem SingleRefinement.through (h : SingleRefinement C)
    {F : RelFun C D} {G : RelFun D C} (e : DiagramInverses F G) :
    DiagramSpan A B ↔ Zigzag (A.follow F) (B.follow F) := by
  refine ⟨fun t => t.zigzag.post F,fun t => h ?_⟩
  exact .join (e.1 I A) (.join (t.post G) (.rev (e.1 I B)))

theorem SingleRefinement.represent (h : SingleRefinement C)
    {F : RelFun C D} {G : RelFun D C} (e : DiagramInverses F G) (X : RelFun I D) :
    Zigzag X ((X.follow G).follow F) ∧
    ∀ A : RelFun I C, Zigzag X (A.follow F) ↔ DiagramSpan A (X.follow G) := by
  have z : Zigzag X ((X.follow G).follow F) := e.2.pre X
  exact ⟨z,fun _ => ⟨fun d => (h.through e).mpr (.join (.rev d) z),
    fun b => .join z (.rev (b.zigzag.post F))⟩⟩

theorem SingleRefinement.transitive (h : SingleRefinement C)
    (a : DiagramSpan A B) (b : DiagramSpan B E) : DiagramSpan A E :=
  h (.join a.zigzag b.zigzag)

theorem SingleRefinement.round_trip (h : SingleRefinement C)
    {F : RelFun C D} {G : RelFun D C} (e : DiagramInverses F G) (A : RelFun I C) :
    DiagramSpan A ((A.follow F).follow G) :=
  h (e.1 I A)

end
end WeakUnits.Ordinary
