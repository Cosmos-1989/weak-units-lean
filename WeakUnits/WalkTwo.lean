module
public import WeakUnits.WalkSection

@[expose] public section

/-!
# Arbitrary-object elimination for two-computads

Values on generators need only satisfy the local boundary judgement.
The result gives a unique value for every two-cell at **each** legal
choice of objects. Equations are tested on the matching pairs.
-/
namespace WeakUnits.Rewriting
variable {P : Rules} {G : Incidence P.Edge} (D : Display G (free P))

structure WalkValues where
  gen : P.Box → D.Val
  ok : ∀ b x y, G.Walk x (P.input b) y → D.valid x y (Cell.box P b) (gen b)

namespace WalkValues
variable {D} (F : WalkValues D)

def letter (b : P.Box) : D.Family where
  base := Cell.box P b
  get _ _ _ := F.gen b
  ok := by
    intro x y w
    exact F.ok b x y (by
      change G.Walk x (Path.box P b).src y at w
      rwa [Path.src_box] at w)

noncomputable def assignment : Assignment P D.algebra where
  gen := F.letter
  src b := Path.src_box P b
  dst b := Path.dst_box P b

theorem base (a : Cell P) : (F.assignment.hom.app a : D.Family).base = a := by
  refine (F.assignment.hom.thenMap D.forget).on_boxes (Algebra.Hom.ident (free P)) ?_ a
  intro b
  exact congrArg Display.Family.base (F.assignment.extends_value.box b)

def ExtendsOn (L : D.Section) := L.Laws ∧ ∀ b x y w, L.get (Cell.box P b) x y w = F.gen b

theorem extension : ∃ L, F.ExtendsOn L ∧ ∀ K, F.ExtendsOn K → K = L := by
  let L := Display.Section.fromMap F.assignment.hom F.base
  have eq (a : Cell P) : L.family a = F.assignment.value a :=
    Display.Section.family_from F.assignment.hom F.base a
  refine ⟨L,⟨Display.Section.laws_from _ F.base,?_⟩,?_⟩
  · intro b x y w
    exact Display.Family.get_eq ((eq _).trans (F.assignment.extends_value.box b)) w w
  rintro K ⟨laws,gen⟩
  apply Display.Section.ext
  intro a
  refine Eq.trans ?_ (eq a).symm
  have ex : Extends F.assignment laws.hom.app := {
    source := laws.hom.src
    target := laws.hom.dst
    unit := laws.hom.unit
    seq := laws.hom.seq
    tensor := laws.hom.tensor
    box := fun b => Display.Family.ext (a := K.family (Cell.box P b)) (b := F.letter b) rfl
      (fun x y w _ => gen b x y w) }
  exact congrFun ex.unique a

end WalkValues

theorem walk_free_two (F : WalkValues D) :
    ∃ L, F.ExtendsOn L ∧ ∀ K, F.ExtendsOn K → K = L := F.extension

end WeakUnits.Rewriting
