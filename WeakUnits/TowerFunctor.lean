module
public import WeakUnits.AlgebraicTower

@[expose] public section

/-! # Functor laws for substitutions induced by a map preserving fillers -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure

theorem determined {m k : Third B B'}
    (o : m.obj = k.obj) (e : m.edge = k.edge)
    (b : ∀ i, (show Box A' from m.box i).image = (show Box A' from k.box i).image)
    (z : ∀ i, (show Filler B' from m.cube i).image = (show Filler B' from k.cube i).image) :
    m = k := by
  have d : drop₁ (drop₂ m) = drop₁ (drop₂ k) := Map₁.ext o e
  have f : drop₂ m = drop₂ k := by
    refine second_ext d (funext fun i => box_ext (A := A') ?_ (b i))
    intro t
    exact (box_side (drop₂ m) i t).symm.trans
      ((congrArg (fun p : First X Y => p.word ((show Box A from i).side t)) d).trans
        (box_side (drop₂ k) i t))
  refine third_ext f (funext fun i => cube_ext (B := B') ?_ (z i))
  intro t
  exact (cube_side m i t).symm.trans
    ((congrArg (fun p : Second A A' => p.grid ((show Filler B from i).side t)) f).trans
      (cube_side k i t))


structure Induced (m : Third B B') (g : Transform X Y) : Prop where
  points : ∀ t : V X disk₀, m.obj t = (g.level 0).app t
  edges : ∀ t : V X disk₁, m.edge t = (g.level 0).app t
  boxes : ∀ t : Box A, (show Box A' from m.box t).image = (g.level 0).app t.image
  cubes : ∀ t : Filler B, (show Filler B' from m.cube t).image = (g.level 0).app t.image

namespace Induced
variable {m : Third B B'} {n : Third B' B''} {r : Third B B'}
    {g : Transform X Y} {k : Transform Y Z}

theorem seq (p : Induced m g) (q : Induced n k) : Induced (m.seq n) (g.thenMap k) :=
  ⟨fun t => (q.points (m.obj t)).trans (congrArg (k.level 0).app (p.points t)),
    fun t => (q.edges (m.edge t)).trans (congrArg (k.level 0).app (p.edges t)),
    fun t => (q.boxes (m.box t)).trans (congrArg (k.level 0).app (p.boxes t)),
    fun t => (q.cubes (m.cube t)).trans (congrArg (k.level 0).app (p.cubes t))⟩

theorem only (p : Induced m g) (q : Induced r g) : m = r :=
  determined (funext fun t => (p.points t).trans (q.points t).symm)
    (funext fun t => (p.edges t).trans (q.edges t).symm)
    (fun t => (p.boxes t).trans (q.boxes t).symm) (fun t => (p.cubes t).trans (q.cubes t).symm)
end Induced

namespace Choices.Preserved
variable {F : Choices X} {G : Choices Y} {H : Choices Z} {g : Transform X Y} {k : Transform Y Z}

theorem id (F : Choices X) : F.Preserved F (Transform.id X) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem seq (p : F.Preserved G g) (q : G.Preserved H k) :
    F.Preserved H (g.thenMap k) :=
  ⟨fun i t => (congrArg (fun a => NatMap.seq a (k.level 0)) (p.path i t)).trans
    (q.path i _),
   fun i t => (congrArg (fun a => NatMap.seq a (k.level 0)) (p.plane i t)).trans
    (q.plane i _),
   fun i t => (congrArg (fun a => NatMap.seq a (k.level 0)) (p.space i t)).trans
    (q.space i _)⟩

theorem induced (p : F.Preserved G g) : Induced p.map g :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem map_id (F : Choices X) : (id F).map = Map₃.ident F.tower.base :=
  determined rfl rfl (fun _ => rfl) (fun _ => rfl)

theorem map_seq (p : F.Preserved G g) (q : G.Preserved H k) :
    (p.seq q).map = p.map.seq q.map :=
  (p.seq q).induced.only (p.induced.seq q.induced)
end Choices.Preserved
end Tower
end
end WeakUnits.Rewriting.Construction
