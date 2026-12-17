module
public import WeakUnits.SimplicialLevels
public import WeakUnits.SkeletonLabels

@[expose] public section

/-! # Simplicial right extension in skeleton coordinates -/
namespace WeakUnits.Theta.Height
open Site
variable {C : Cat} {S : Support C} (d : Height S)
    {x y z : C.Obj} {K L : SetPre C} {X Y : Pre C}

/-- Reindex a label along a map of shapes. -/
noncomputable def move (f : C.hom x y) (p : Label (d.sk y) K) :
    Label (d.sk x) K where
  val g h := p.val (C.mul g f) (d.target g f h)
  natural a g h := (p.congr _ _ (C.assoc a g f)).trans (p.natural a _ (d.target g f h))

theorem move_unit (p : Label (d.sk x) K) : d.move (C.unit _) p = p :=
  Label.ext fun f _ => p.congr _ _ (C.right f)

theorem move_mul (f : C.hom x y) (g : C.hom y z) (p : Label (d.sk z) K) :
    d.move f (d.move g p) = d.move (C.mul f g) p :=
  Label.ext fun a _ => p.congr _ _ (C.assoc a f g)

noncomputable def cosk (K : SetPre C) : SetPre C where
  obj x := Label (d.sk x) K
  res := d.move
  ident := d.move_unit
  comp := d.move_mul

noncomputable def right (X : Pre C) : Pre C where
  obj x :=
    { obj := fun n => Label (d.sk x) (X.level n)
      act := fun u p => p.post (X.operator u)
      ident := fun _ => Label.ext fun _ _ => (X.obj _).ident _
      comp := fun u v _ => Label.ext fun _ _ => (X.obj _).comp u v _ }
  act f := ⟨d.move f,fun _ _ => rfl⟩
  ident := d.move_unit
  comp := d.move_mul

noncomputable def map (a : Transform X Y) : Transform (d.right X) (d.right Y) where
  val _ := ⟨fun {n} p => Label.post p (a.level n),
    fun u _ => Label.ext fun _ _ => (a.val _).natural u _⟩
  natural _ _ := rfl

noncomputable def unitAt (K : SetPre C) : NatMap K (d.cosk K) where
  app t := ⟨fun f _ => K.res f t,fun f g _ => (K.comp f g t).symm⟩
  natural f t := Label.ext fun g _ => K.comp g f t

noncomputable def unit (X : Pre C) : Transform X (d.right X) where
  val _ := ⟨fun {n} => (d.unitAt (X.level n)).app,
    fun u t => Label.ext fun f _ => (X.act f).natural u t⟩
  natural := fun {_ _ n} f t => (d.unitAt (X.level n)).natural f t

theorem unit_natural (a : Transform X Y) :
    (d.unit X).thenMap (d.map a) = a.thenMap (d.unit Y) :=
  Transform.ext fun _ _ t => Label.ext fun f _ => a.natural f t

theorem unit_map (K : SetPre C) {x} (t : K.obj x) :
    (d.unitAt K).app t = (yoneda K t).label.restr (top _) := rfl

theorem unit_bijective (K : SetPre C) (h : d.low x) :
    Function.Injective (@(d.unitAt K).app x) ∧
      ∀ b, ∃ t : K.obj x, (d.unitAt K).app t = b := by
  have k : (d.sk x).has (C.unit x) := d.source _ h
  constructor
  · intro u v e
    exact (K.ident u).symm.trans ((Label.at_eq e _ k).trans (K.ident v))
  intro b
  refine ⟨Label.val b _ k,Label.ext ?_⟩
  intro y f l
  exact (Label.natural b f _ k).symm.trans (Label.congr b _ _ (C.right f))

end WeakUnits.Theta.Height
