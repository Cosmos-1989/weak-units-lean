module
public import WeakUnits.WireDiagrams

@[expose] public section

/-! # The wire graph is independent of the expression -/
namespace WeakUnits.Cells.Plane.Ports
open Wiring.Address
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {x y z : Tile G} {l m n : Forest}
    {P Q : Name → Name → Prop}

theorem Draw.track (v : Draw D x l m P) :
    ∃ u, (decorate D G).run x l m u ∧ P = adjacent D u := by
  let F := decorate D G
  induction v with
  | box g l k =>
    refine ⟨Tile.symbol (G := Tagged G) (g,l),⟨_,⟨k,rfl,rfl⟩,rfl⟩,?_⟩
    funext a b
    exact propext (at_letter (G := G) (D := D) (t := (g,l))).symm
  | @across x y z l r m s P Q p _ _ a b =>
    obtain ⟨u,i,rfl⟩ := a
    obtain ⟨v,j,rfl⟩ := b
    obtain ⟨w,g⟩ := Product.across (x := u) (y := v) (by
      rw [((F.rigid x).shape i).1,((F.rigid y).shape j).1]
      exact p.horizontal.1.line.2.1)
    exact ⟨w,F.across p g i j,funext fun _ => funext fun _ => propext (joined g).symm⟩
  | @down x y z l m n P Q p _ _ a b =>
    obtain ⟨u,i,rfl⟩ := a
    obtain ⟨v,j,rfl⟩ := b
    obtain ⟨w,g⟩ := Product.down (x := u) (y := v) (by
      rw [((F.rigid x).shape i).2,((F.rigid y).shape j).1]
      exact p.vertical.2.1)
    exact ⟨w,F.down p g i j,funext fun _ => funext fun _ => propext (joined g).symm⟩

theorem Draw.unique (u : Draw D x l m P) (v : Draw D x l n Q) : m = n ∧ P = Q := by
  obtain ⟨a,p,rfl⟩ := u.track
  obtain ⟨b,q,rfl⟩ := v.track
  obtain ⟨r,e⟩ := (projection D G).toFunctional.deterministic p q rfl
  exact ⟨r,congrArg (adjacent D) e⟩

theorem Draw.recovers (v : Draw D x (roots D x) m P) :
    P = adjacent D (label D x) :=
  (v.unique (reveal (assigned D x).choose_spec.choose_spec)).2

theorem wire_graph (D : Widths U) (x : Tile G) :
    ∃ m P, Draw D x (roots D x) m P ∧
      ∀ n Q, Draw D x (roots D x) n Q → n = m ∧ Q = P :=
  ⟨_,_,reveal (assigned D x).choose_spec.choose_spec,fun _ _ h =>
    h.unique (reveal (assigned D x).choose_spec.choose_spec)⟩

theorem no_seam (v : Draw D x (roots D x) m P) :
    Reachable P ↔ ∀ a b, ¬ H a b x := by
  rw [v.recovers]
  exact ⟨fun t a b e => (connected_iff _ _).mp t e,fun t => (connected_iff _ _).mpr
    (fun {a b} => t a b)⟩

end WeakUnits.Cells.Plane.Ports
