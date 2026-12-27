module
public import WeakUnits.PrescribedRim

@[expose] public section

/-! # Transport along the prescribed rim on each parallel boundary -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open Pasting.Arc (Covers Separates Rel Joins Pairs)
open CellLevel

abbrev boundaryMap (Z : Pre (siteCat (n+1))) :=
  evaluate Z ((bound (n+1)).sk (peak (n+1)))

namespace CellLevel
variable (L : CellLevel n) {A : Four.{0}} {Z : Pre (siteCat (n+1))}
    (v : NatMap (L.hi.nerve A) (Z.level 0))

def CoversCells : Prop :=
  ∀ (w : L.wall A) (y : (Z.obj (peak (n+1))).obj 0),
    (∀ i, (Z.act (L.rim.sides.face i)).app y =
      v.app ((L.rim.coord A).inc (L.side w i))) →
    ∃ x : (L.layer A).X w, Rel (boundaryMap Z) y (v.app (L.disk ⟨w,x⟩))

def Distinguishes : Prop :=
  ∀ (w : L.wall A), Separates (boundaryMap Z) (fun x : (L.layer A).X w => v.app (L.disk ⟨w,x⟩))

end CellLevel
namespace LowerPath
variable (h : LowerPath L P T)

def CoversAt : Prop := ∀ j a, L.CoversCells (Z := T.obj a) ((h.label j).val a)
def SeparatesAt : Prop := ∀ j a, L.Distinguishes (Z := T.obj a) ((h.label j).val a)

variable (r : L.HasRims) (w : L.wall (D a))

abbrev rim := (r (A := D a) (Z := T.obj a) (h.path.val a) w).choose

theorem rim_value (i) :
    (h.rim r w).val _ ((bound _).source (L.rim.sides.face i) (up_low _)) = h.trace w i :=
  (r (A := D a) (Z := T.obj a) (h.path.val a) w).choose_spec i

theorem over (j : Fin 2) (x : Actual P L w j) :
    (boundaryMap (T.obj a)).app (h.value w j x) = atEnd (h.rim r w) j := by
  apply L.rim.detects
  intro i
  exact (h.restrict_value w j x i).trans (congrArg
    (fun z => atEnd (X := (T.obj a).obj (up (topShape n))) z j) (h.rim_value r w i).symm)

theorem covers (c : h.CoversAt) (j : Fin 2) :
    Covers (boundaryMap (T.obj a)) (atEnd (h.rim r w) j) (h.value w j) := by
  refine ⟨h.over r w j,?_⟩
  intro y e
  apply c j a (wall P L w j) y
  intro i
  have p := Site.Label.at_eq e _ ((bound _).source (L.rim.sides.face i) (up_low _))
  exact p.trans ((congrArg (fun z => atEnd (X := (T.obj a).obj (up (topShape n))) z j)
    (h.rim_value r w i)).trans ((h.ends a j (L.side w i)).trans
      (congrArg ((h.label j).val a).app (congrArg (L.rim.coord _).inc
        (L.onSide ((P.leg j).val a) w i)))))

theorem separates (s : h.SeparatesAt) (j : Fin 2) :
    Separates (boundaryMap (T.obj a)) (h.value w j) :=
  s j a (wall P L w j)

abbrev Graph := Pairs (boundaryMap (T.obj a)) (h.rim r w) (h.value w 0) (h.value w 1)

def graph (x : h.Generator a w) : h.Graph r w := by
  refine ⟨(x.cell 0,x.cell 1),x.edge,x.ends 0,x.ends 1,?_⟩
  exact L.rim.detects (fun i => (x.sides i).trans (h.rim_value r w i).symm)

def ofGraph (x : h.Graph r w) : h.Generator a w :=
  let c : ∀ j, Actual P L w j := Fin.cases x.left (Fin.cases x.right (fun i => Fin.elim0 i))
  let s := x.property.choose_spec
  ⟨c,x.property.choose,by
    intro j
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · exact s.1
    exact s.2.1,fun i => (Site.Label.at_eq s.2.2 _ ((bound _).source (L.rim.sides.face i)
      (up_low _))).trans (h.rim_value r w i)⟩

theorem graph_surjective : Function.Surjective (h.graph r w) :=
  fun x => ⟨h.ofGraph r w x,rfl⟩

include r in
theorem hits (k : InjectiveFibrant (T.obj a)) (c : h.CoversAt) (j : Fin 2)
    (x : Actual P L w j) : ∃ t : h.Generator a w, t.cell j = x := by
  obtain ⟨u,v⟩ := Pairs.onto (evaluate_fib k _) (h.covers r w c 0) (h.covers r w c 1)
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · obtain ⟨t,rfl⟩ := u x
    exact ⟨h.ofGraph r w t,rfl⟩
  obtain ⟨t,rfl⟩ := v x
  exact ⟨h.ofGraph r w t,rfl⟩

include r in
theorem surjective (k : InjectiveFibrant (T.obj a)) (c : h.CoversAt) (j : Fin 2) :
    Function.Surjective ((h.projectAt j a).val w) := by
  intro x
  obtain ⟨t,rfl⟩ := h.hits r w k c j x
  exact ⟨includeGen _ t,rfl⟩

include r in
theorem determined (k : InjectiveFibrant (T.obj a)) (s : h.SeparatesAt)
    (x y : h.Generator a w) (j : Fin 2) (e : x.cell j = y.cell j) : x.cell = y.cell := by
  have i : h.graph r w x = h.graph r w y := by
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · exact Pairs.left_injective (evaluate_fib k _) (h.separates w s 1) e
    exact Pairs.right_injective (evaluate_fib k _) (h.separates w s 0) e
  funext l
  rcases (show l = 0 ∨ l = 1 from by omega) with rfl|rfl
  · exact congrArg Pairs.left i
  exact congrArg Pairs.right i

end LowerPath

end
end WeakUnits.Theta.Indexed
