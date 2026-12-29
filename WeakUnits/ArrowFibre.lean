module
public import WeakUnits.StrictPanel

@[expose] public section

/-! # Strictness and composition for arrows with fixed endpoints -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace ArrowFibre
variable {C : Cat} (E : Interval.Enriched C) {a b c d : E.Obj} {u v : C.Obj}

def Between (a b : E.Obj) (s : E.hom.obj u) : Prop := E.src s = a ∧ E.dst s = b

abbrev fibre (a b : E.Obj) : SetPre C where
  obj x := {s : E.hom.obj x // Between E a b s}
  res f s := ⟨E.hom.res f s.val,(E.domain f _).trans s.property.1,
    (E.codomain f _).trans s.property.2⟩
  ident s := Subtype.ext (E.hom.ident s.val)
  comp f g s := Subtype.ext (E.hom.comp f g s.val)

def forget (a b : E.Obj) : NatMap (fibre E a b) E.hom :=
  ⟨Subtype.val,fun _ _ => rfl⟩

theorem strict {S : Support C} (k : Strings.ConstantOn S)
    (e : StrictSegal S E.hom) (a b : E.Obj) : StrictSegal S (fibre E a b) := by
  intro x
  apply bij_unique
  · intro s t h
    exact Subtype.ext ((e x).separated fun f g => congrArg Subtype.val (Label.at_eq h f g))
  intro p
  obtain ⟨q,h⟩ := (e x).onto (p.post (forget E a b))
  have r {y} (f : C.hom y x) g : E.hom.res f q.point = (p.val f g).val :=
    (q.repr f).trans (Label.at_eq h f g)
  obtain ⟨y,f,g⟩ := Strings.core_point k x
  have w := (p.val f g).property
  refine ⟨⟨q.point,?_,?_⟩,Label.ext fun u j => Subtype.ext (r u j)⟩
  · exact (E.domain f _).symm.trans ((congrArg E.src (r f g)).trans w.1)
  · exact (E.codomain f _).symm.trans ((congrArg E.dst (r f g)).trans w.2)

def unit (a : E.Obj) (u : C.Obj) : (fibre E a a).obj u :=
  ⟨E.unit a,E.src_unit a,E.dst_unit a⟩

theorem matchAt (s : (fibre E a b).obj u) (t : (fibre E b c).obj u) :
    E.dst s.val = E.src t.val := s.property.2.trans t.property.1.symm

def mul (s : (fibre E a b).obj u) (t : (fibre E b c).obj u) : (fibre E a c).obj u :=
  ⟨E.mul s.val t.val,(E.source (matchAt E s t)).trans s.property.1,
    (E.target (matchAt E s t)).trans t.property.2⟩

theorem res_mul (f : C.hom u v) (s : (fibre E a b).obj v) (t : (fibre E b c).obj v) :
    (fibre E a c).res f (mul E s t) = mul E ((fibre E a b).res f s) ((fibre E b c).res f t) :=
  Subtype.ext (E.mul_res f _ _ (matchAt E s t))

theorem left (s : (fibre E a b).obj u) : mul E (unit E a u) s = s := by
  apply Subtype.ext
  exact (congrArg (fun z => E.mul (E.unit z) s.val) s.property.1.symm).trans (E.left s.val)

theorem right (s : (fibre E a b).obj u) : mul E s (unit E b u) = s := by
  apply Subtype.ext
  exact (congrArg (fun z => E.mul s.val (E.unit z)) s.property.2.symm).trans (E.right s.val)

theorem assoc (s : (fibre E a b).obj u) (t : (fibre E b c).obj u) (w : (fibre E c d).obj u) :
    mul E (mul E s t) w = mul E s (mul E t w) :=
  Subtype.ext (E.assoc (matchAt E s t) (matchAt E t w))

end ArrowFibre
end
end WeakUnits.StrictTower
