module
public import WeakUnits.TamRecSpan
public import WeakUnits.Coreflection

@[expose] public section

/-!
# Comparison on categories of diagrams with recursive coverage

The category on one side consists of multisimplicial spaces with the
tuple Segal and bottom fibre tests. On the other it consists of the
discrete diagrams with strong recursive Segal maps. We compare their
ordinary localizations and construct vertical homotopies on their
relative nerves. The marking here asks for surjectivity on actual
objects at every positive depth. It does not assume a theorem identifying
these categories with the localizations of §15.
-/
namespace WeakUnits.Tamsamani.Recursive
open Transfer WeakUnits.Ordinary WeakUnits.Rezk
universe u v
variable {n : Nat} {X Y Z : Space.{u} n} {f : Hom X Y} {g : Hom Y Z}

def η (h : Strong X) : Hom X (D X) :=
  (lift (strong_globular h) (Hom.id X)).comp (left X)

theorem η_iso (h : Strong X) : Iso (η h) := by
  have a : Iso (lift (strong_globular h) (Hom.id X)) :=
    fun _ _ => ⟨fun _ _ e => congrArg Subtype.val e,fun y => ⟨y.val,rfl⟩⟩
  exact iso_comp a (iso_projection (fun x s t => Subtype.ext (strong_set h x.val s t)))

theorem η_nat (h : Strong X) (j : Strong Y) (f : Hom X Y) :
    f.comp (η j) = (η h).comp (mapD f) := by
  apply Hom.ext
  intro p k x
  exact congrArg (cls (H Y)) (Subtype.ext (f.nat (Op.ident p) (Delta.point 0) x).symm)

theorem strong_map (h : Strong X) (j : Strong Y) (f : Hom X Y) :
    DiscreteCoverage f ↔ Covers f :=
  (across_iff _ _ _ (η_iso h) (η_iso j)
    (fun x => congrArg (fun t => t.app x) (η_nat h j f).symm)).trans (detect_map _).symm

theorem comp_discrete (a : DiscreteCoverage f) (b : DiscreteCoverage g) :
    DiscreteCoverage (f.comp g) := by
  induction n with
  | zero => exact iso_comp a b
  | succ n ih =>
    exact ⟨b.1.comp a.1, fun m t => ih (a.2 m t) (b.2 m _)⟩

theorem comp_covers (a : Covers f) (b : Covers g) : Covers (f.comp g) := by
  rw [detect_map,mapD_comp]
  exact comp_discrete ((detect_map _).mp a) ((detect_map _).mp b)

theorem covers_H (a : Covers f) : Covers (mapH f) := by
  have e := congrArg mapD (inclusion_natural f)
  rw [mapD_comp,mapD_comp] at e
  exact (detect_map _).mpr ((across_iff _ _ _ (D_inclusion X) (D_inclusion Y)
    (fun x => congrArg (fun t => t.app x) e.symm)).mpr ((detect_map _).mp a))

def models (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // Model X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Covers f

def sets (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // Strong X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := DiscreteCoverage f

def j (n : Nat) : RelFun (sets.{u} n) (models n) where
  obj X := ⟨X.val,strong_model X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak := by
    intro X Y f h
    exact (strong_map X.property Y.property f).mp h

def components (n : Nat) : RelFun (models.{u} n) (sets n) where
  obj X := ⟨D X.val,(detect_object _).mp X.property.1⟩
  map f := mapD f
  one _ := mapD_id _
  mul _ _ := mapD_comp _ _
  weak f h := (detect_map f).mp h

def middle (n : Nat) : RelFun (models.{u} n) (models n) where
  obj X := ⟨H X.val,H_model X.property⟩
  map f := mapH f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := covers_H h

def rightLeg (n : Nat) (K : Edge (models.{u} n) → Prop) :
    Leg (restrict (middle n) K) (restrict (.identity _) K) where
  atObj X := inclusion X.val
  we X := (comparison_span X.property).2.2.1
  square e _ := inclusion_natural e.arrow

def leftLeg (n : Nat) (K : Edge (models.{u} n) → Prop) :
    Leg (restrict (middle n) K) (restrict ((components n).follow (j n)) K) where
  atObj X := left X.val
  we X := (comparison_span X.property).2.2.2.1
  square e _ := left_natural e.arrow

def unitLeg (n : Nat) (K : Edge (sets.{u} n) → Prop) :
    Leg (restrict (.identity _) K) (restrict ((j n).follow (components n)) K) where
  atObj X := η X.property
  we X := iso_coverage (η_iso X.property)
  square e _ := η_nat _ _ e.arrow

theorem ordinary (n : Nat) : Ordinary.Equivalence (j.{u} n).induced :=
  ordinary_comparison (j n) (components n) (fun _ => .step (unitLeg _ _))
    (.join (.rev (.step (rightLeg _ _))) (.step (leftLeg _ _)))

theorem ordinary_inverse (n : Nat) : Ordinary.Equivalence (components.{u} n).induced :=
  ordinary_comparison (components n) (j n)
    (fun _ => .join (.rev (.step (rightLeg _ _))) (.step (leftLeg _ _)))
    (.step (unitLeg _ _))


open WeakUnits.Coreflection WeakUnits.CutMaps

/-- Only composition of marked arrows is needed for a prism.
Literal object surjectivity does not cancel against a second surjection. -/
def Closed (C : Ordinary.Relative.{u,v}) : Prop :=
  ∀ {a b c} {f : C.Hom a b} {g : C.Hom b c},
    C.weak f → C.weak g → C.weak (C.mul f g)

theorem models_closed (n : Nat) : Closed (models.{u} n) :=
  fun h t => comp_covers h t

theorem sets_closed (n : Nat) : Closed (sets.{u} n) :=
  fun h t => comp_discrete h t

variable {C : Ordinary.Relative.{u,v}} {F G : RelFun C C}

def gridHomotopy (hc : Closed C) {J K : Thin} {A B : Grid C J K}
    (t : Transformation A.val B.val) (v : Map J Nerve.interval) : Grid C J K :=
  ⟨{ atPos := fun x i => endAt A.val B.val x i (v.app x)
     act := fun h k => cross t h k _ _ (v.mono h)
     unit := fun _ _ => cross_one t _ _ _
     law := fun h l a b => cross_mul t h l a b _ _ _ (v.mono h) (v.mono l) },
    by
      intro x y h i
      have w (r s : Bool) (l : r = true → s = true) :
          C.weak (cross t h (K.refl i) r s l) := by
        cases r <;> cases s
        · exact A.property h i
        · exact hc (A.property h i) (t.weak y i)
        · contradiction
        · exact B.property h i
      exact w _ _ _⟩

def homotopyLeg (hc : Closed C)
    (L : Leg (restrict F (fun _ => True)) (restrict G (fun _ => True))) :
    VerticalHomotopy (nerveMap F) (nerveMap G) where
  hom := {
    app x := gridHomotopy hc (A := send F x.2) (B := send G x.2) (actOnGrid L x.2)
      (thenMap (ordinalMap x.1) Rezk.time)
    nat _ _ _ := rfl }
  start _ := rfl
  finish _ := rfl

/-- The composite on discrete objects is directly homotopic to the
identity. On spaces the two homotopies start at the nerve map of H.
The maps and homotopies are natural in both simplicial coordinates. -/
theorem bisimplicial (n : Nat) :
    Nonempty (VerticalHomotopy (Hom.id _)
      ((nerveMap (j.{u} n)).comp (nerveMap (components n)))) ∧
    Nonempty (VerticalHomotopy (nerveMap (middle.{u} n)) (Hom.id _)) ∧
    Nonempty (VerticalHomotopy (nerveMap (middle.{u} n))
      ((nerveMap (components n)).comp (nerveMap (j n)))) :=
  ⟨⟨homotopyLeg (sets_closed n) (unitLeg _ _)⟩,
    ⟨homotopyLeg (models_closed n) (rightLeg _ _)⟩,
    ⟨homotopyLeg (models_closed n) (leftLeg _ _)⟩⟩

end WeakUnits.Tamsamani.Recursive
