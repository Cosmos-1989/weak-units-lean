module
public import WeakUnits.ObjectTupleTransport

@[expose] public section

/-! # Homotopic restrictions with every original vertex fixed -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices
namespace Transport
variable {F : RelFun C D} {h : Ids C} {k : Ids D} {l : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T T' : Transport F h k l s w e)
variable {m : Nat}

theorem stationary (p : Hom (cylinder (CSS.presentation C)) (CSS.presentation D))
    (r : (cyl (includeObj h)).comp p = (forget _).comp (selected k s))
    {q : Shape 0} {d : Nat} (x : Fin (m+1) → C.Obj)
    (u : (fibre (CSS.presentation C) (vertices h x)).pt q d) (t : Delta d 1) :
    Tamsamani.Over (CSS.presentation D) (vertices k (s ∘ x)) (p.app (p := cons m q) (k := d) (t,u.val)) := by
  intro i
  erw [← p.nat]
  change p.app (p := cons 0 q) (k := d)
    (t,(CSS.presentation C).res (join (Delta.point i) (Op.ident q)) (Delta.ident d) u.val) = _
  rw [u.property i]
  exact app_eq r (p := cons 0 q) (k := d) (t,x i)

theorem independent (x : Fin (m+1) → C.Obj) : Homotopic (T.strings x) (T'.strings x) := by
  obtain ⟨p,a,b,r⟩ := T.common T'
  let u : Hom (cylinder (fibre (CSS.presentation C) (vertices h x)))
      (fibre (CSS.presentation D) (vertices k (s ∘ x))) := {
    app := fun {q d} z => ⟨p.app (p := cons m q) (k := d) (z.1,z.2.val),
      stationary p r x z.2 z.1⟩
    nat := fun {q q' d d'} i l z =>
      Subtype.ext (p.nat (join (Delta.ident m) i) l (z.1,z.2.val)) }
  exact .of_edge u (Hom.ext fun z => Subtype.ext (app_eq a z.val))
    (Hom.ext fun z => Subtype.ext (app_eq b z.val))

theorem action_independent (a b : C.Obj) : Homotopic (T.action a b) (T'.action a b) := by
  obtain ⟨p,r,l,d⟩ := T.common T'
  let u : Hom (cylinder (maps h a b)) (maps k (s a) (s b)) := {
    app := fun {q j} z => ⟨p.app (p := cons 1 q) (k := j) (z.1,z.2.val),by
      intro i
      erw [← p.nat]
      change p.app (p := cons 0 q) (k := j)
        (z.1,(CSS.presentation C).res (join (Delta.point i) (Op.ident q))
          (Delta.ident j) z.2.val) = _
      rw [z.2.property i]
      rcases two i with rfl|rfl
      · exact app_eq d (p := cons 0 q) (k := j) (z.1,a)
      exact app_eq d (p := cons 0 q) (k := j) (z.1,b)⟩
    nat := fun i t z => Subtype.ext (p.nat (join (Delta.ident 1) i) t (z.1,z.2.val)) }
  exact .of_edge u (Hom.ext fun z => Subtype.ext (app_eq r z.val))
    (Hom.ext fun z => Subtype.ext (app_eq l z.val))

end Transport
end Vertices
end
end WeakUnits.Rezk.Kan.MG
