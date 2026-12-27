module
public import WeakUnits.IndexedGenerators
public import WeakUnits.NestedPaths

@[expose] public section

/-! # Fibrations and prescribed paths on natural mapping spaces -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp PartialMap KanFibration)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {L M : Source J C} {T : Target J C}

/-- A Kan fibration at every arrow of a small diagram gives a Kan
fibration on strict natural mapping spaces when the target is split. -/
theorem project_fibration (i : SourceMap L M) (h : T.Splitting)
    (k : ∀ {a b}, J.Hom a b → KanFibration (along (i.val b) (T.obj a))) :
    KanFibration (project i T) := by
  intro K U V u w x y e
  let d := Family.unpack x
  let q := Family.unpack y
  have b : d.pre i = q.sub u := congrArg Family.unpack e
  have l : Local i u d q := by
    intro a b j n t _ v
    exact k j (Bifunctor.frame u n) (Bifunctor.anodyne_frame n w) t _ v
  obtain ⟨z,f,g⟩ := lift_split i u d q h b l
  exact ⟨z.pack,congrArg Family.pack f,congrArg Family.pack g⟩

/-- The local path comparisons may depend on the actual two endpoints
over each arrow. No tests for other endpoints are needed. -/
theorem project_paths (i : SourceMap L M) (h : T.Splitting)
    (e : Fin 2 → (maps M T).obj 0)
    (k : ∀ {a b} (j : J.Hom a b), PathRestriction.All (along (i.val b) (T.obj a))
      (fun v => (cross M T j).app (e v))) :
    PathRestriction.All (project i T) e := by
  intro g r L' W
  refine natural_split i _ _ h (Pasting.Arc.over _ _ _ r) ?_ W
  intro a b j
  rw [endpoints,image]
  exact k j _ (fun t => (congrArg (cross L T j).app (r t)).trans
    ((cross L T j).natural _ g))

end
end WeakUnits.Theta.Indexed
