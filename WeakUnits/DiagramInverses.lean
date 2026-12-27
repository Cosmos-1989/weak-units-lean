module
public import WeakUnits.Rezk

@[expose] public section

/-! # Relative functors inverse on all small diagrams -/

namespace WeakUnits.Ordinary
universe u v w z
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section

/-- A strict natural transformation, objectwise a weak equivalence. -/
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)

/-- A zigzag through relative diagrams over the very same index. -/
inductive Zigzag : RelFun I C → RelFun I C → Prop
  | step {u v} : Change u v → Zigzag u v
  | refl (u) : Zigzag u u
  | rev {u v} : Zigzag u v → Zigzag v u
  | join {u v w} : Zigzag u v → Zigzag v w → Zigzag u w

def OnDiagrams (F : RelFun C C) : Prop :=
  ∀ (I : Relative.{0,0}) (u : RelFun I C), Zigzag u (u.follow F)

/-- The right zigzag is global. On the left each small diagram
has its own zigzag. Neither side requires a chosen system of units. -/
def DiagramInverses (F : RelFun C D) (G : RelFun D C) : Prop :=
  OnDiagrams (F.follow G) ∧ Zigzag (.identity D) (G.follow F)

theorem Zigzag.post {u v : RelFun I C} (h : Zigzag u v) (F : RelFun C D) :
    Zigzag (u.follow F) (v.follow F) := by
  induction h with
  | step e =>
    exact .step ⟨fun x => F.map (e.val x),fun x => F.weak _ (e.weak x),
      fun f => (F.mul _ _).symm.trans ((congrArg F.map (e.natural f)).trans (F.mul _ _))⟩
  | refl => exact .refl _
  | rev _ t => exact .rev t
  | join _ _ t s => exact .join t s

theorem Zigzag.pre {J : Relative.{w,z}} {u v : RelFun J C} (h : Zigzag u v) (F : RelFun I J) :
    Zigzag (F.follow u) (F.follow v) := by
  induction h with
  | step e => exact .step ⟨fun x => e.val _,fun x => e.weak _,fun f => e.natural (F.map f)⟩
  | refl => exact .refl _
  | rev _ t => exact .rev t
  | join _ _ t s => exact .join t s

theorem Zigzag.chain {F G : RelFun C C} (h : Rezk.NaturalChain F G) (u : RelFun I C) :
    Zigzag (u.follow F) (u.follow G) := by
  induction h with
  | step e =>
    exact .step ⟨fun x => e.atObj (u.obj x),fun x => e.we _,
      fun f => e.square ⟨_,_,u.map f⟩ trivial⟩
  | refl => exact .refl _
  | rev _ t => exact .rev t
  | join _ _ t s => exact .join t s

theorem OnDiagrams.trans {F G : RelFun C C} (h : OnDiagrams F) (k : Rezk.NaturalChain F G) :
    OnDiagrams G := fun I u => .join (h I u) (.chain k u)

theorem DiagramInverses.comp {F : RelFun C D} {G : RelFun D C} {U : RelFun D E} {V : RelFun E D}
    (a : DiagramInverses F G) (b : DiagramInverses U V) :
    DiagramInverses (F.follow U) (V.follow G) :=
  ⟨fun I u => .join (a.1 I u) ((b.1 I (u.follow F)).post G),
   .join b.2 ((a.2.pre V).post U)⟩

end
end WeakUnits.Ordinary
