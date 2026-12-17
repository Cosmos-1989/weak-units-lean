module
public import WeakUnits.TamRecDiagrams

@[expose] public section

/-!
# Relative comparison for diagrams with recursive essential surjectivity

The discrete side uses DK, defined by inverse triangles and the hom
test one dimension down. On the space side the test uses diagrams of
components for the vertex classes and strict fibres for homs. Both
object and map criteria have already been proved to be detected by D.
The target is an intermediate relative category. There is no assumption
of an identification with fibrant complete n-fold Segal spaces.
-/
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer WeakUnits.Ordinary WeakUnits.Rezk WeakUnits.Coreflection
universe u
variable {n : Nat} {X Y : Space.{u} n}

def Diagram (X : Space n) : Prop := Input X ∧ FibreCondition X

theorem diagram_H (h : Diagram X) : Diagram (H X) :=
  ⟨(detect_T _).mpr ((iso (D_inclusion X)).mpr ((detect_T _).mp h.1)),
   globular_fills (globular_H X) (left_lifting X h.2)⟩

def unit (h : T X) : Hom X (D X) :=
  (lift (globular h) (Hom.id X)).comp (left X)

theorem unit_iso (h : T X) : Iso (unit h) := by
  have a : Iso (lift (globular h) (Hom.id X)) :=
    fun _ _ => ⟨fun _ _ e => congrArg Subtype.val e,fun y => ⟨y.val,rfl⟩⟩
  exact iso_comp a (iso_projection (fun x s t => Subtype.ext (isSet h x.val s t)))

theorem unit_nat (h : T X) (j : T Y) (f : Hom X Y) :
    f.comp (unit j) = (unit h).comp (mapD f) := by
  apply Hom.ext
  intro p k x
  exact congrArg (cls (H Y)) (Subtype.ext (f.nat (Op.ident p) (Delta.point 0) x).symm)

theorem diagram_j (h : T X) : Diagram X :=
  ⟨(detect_T _).mpr ((iso (unit_iso h)).mp h),set_condition (isSet h)⟩

theorem map_j (h : T X) (j : T Y) (f : Hom X Y) :
    DK f ↔ FibreDK f :=
  (transport _ _ _ (unit_iso h) (unit_iso j)
    (fun x => congrArg (fun t => t.app x) (unit_nat h j f).symm)).trans (detect _).symm

theorem comparison_span (h : Diagram X) :
    Diagram (H X) ∧ T (D X) ∧ FibreDK (inclusion X) ∧ FibreDK (left X) ∧
    (∀ p, Fills (H X) p) :=
  ⟨diagram_H h,(detect_T X).mp h.1,
   (detect _).mpr (of_iso (D_inclusion X)),(detect _).mpr (of_iso (D_left X)),
   left_lifting X h.2⟩

theorem comparison_of_lifts (a : SpineLifts X) (b : FibreCondition X) :
    Diagram (H X) ∧ T (D X) ∧ FibreDK (inclusion X) ∧ FibreDK (left X) ∧
    (∀ p, Fills (H X) p) := comparison_span ⟨input_of_lifts a,b⟩

def models (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // Diagram X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := FibreDK f

def sets (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // T X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := DK f

def j (n : Nat) : RelFun (sets.{u} n) (models n) where
  obj X := ⟨X.val,diagram_j X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak := by
    intro X Y f h
    exact (map_j X.property Y.property f).mp h

def components (n : Nat) : RelFun (models.{u} n) (sets n) where
  obj X := ⟨D X.val,(detect_T _).mp X.property.1⟩
  map f := mapD f
  one _ := mapD_id _
  mul _ _ := mapD_comp _ _
  weak f h := (detect f).mp h

def middle (n : Nat) : RelFun (models.{u} n) (models n) where
  obj X := ⟨H X.val,diagram_H X.property⟩
  map f := mapH f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := fibre_H h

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
  atObj X := unit X.property
  we X := of_iso (unit_iso X.property)
  square e _ := unit_nat _ _ e.arrow

theorem ordinary (n : Nat) : Ordinary.Equivalence (j.{u} n).induced :=
  ordinary_comparison (j n) (components n) (fun _ => .step (unitLeg _ _))
    (.join (.rev (.step (rightLeg _ _))) (.step (leftLeg _ _)))

theorem ordinary_inverse (n : Nat) : Ordinary.Equivalence (components.{u} n).induced :=
  ordinary_comparison (components n) (j n)
    (fun _ => .join (.rev (.step (rightLeg _ _))) (.step (leftLeg _ _)))
    (.step (unitLeg _ _))


theorem models_closed (n : Nat) : Closed (models.{u} n) :=
  fun h t => fibre_comp h t

theorem sets_closed (n : Nat) : Closed (sets.{u} n) :=
  fun h t => comp h t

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

end WeakUnits.Tamsamani.Recursive.Essential
