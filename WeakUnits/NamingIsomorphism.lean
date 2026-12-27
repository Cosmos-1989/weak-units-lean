module
public import WeakUnits.NamedOccurrences

@[expose] public section

/-! # Unique naming gives an isomorphism on the entire category of presentations -/

namespace WeakUnits.Theta.Positive.PureSite.Term.Naming
open Site Strings Collapse Rect Attachment
variable {n : Nat} {P Q : SetPre (siteCat n)} {p : Cell P} {f : Site.NatMap P Q}
noncomputable section

variable (h : Naming f p)

def relabel (i : Presentation (f.app p)) : Presentation p :=
  let s := h.lift i.high i.label i.value
  ⟨i.src,i.high,i.nonglobe,s.choose,s.choose_spec.1⟩

theorem erased (i : Presentation (f.app p)) :
    f.app (h.relabel i).label = i.label :=
  (h.lift i.high i.label i.value).choose_spec.2

def inverse : Ordinary.Fun (presentations (f.app p)) (presentations p) where
  obj i := h.relabel i
  map {i j} g := by
    refine ⟨g.val,g.property.1,h.unique i.high _ _ ?_ (h.relabel i).value ?_⟩
    · exact (total_res g.val g.property.1 i.high j.high _).trans (h.relabel j).value
    exact (f.natural g.val _).trans
      ((congrArg (Q.res g.val) (h.erased j)).trans (g.property.2.trans (h.erased i).symm))
  one _ := rfl
  mul _ _ := rfl

theorem back (i : Presentation (f.app p)) : (change f p).obj (h.relabel i) = i := by
  rcases i with ⟨a,t,r,s,e⟩
  have k := h.erased ⟨a,t,r,s,e⟩
  have aux (y : Q.obj a) (j : total t y = f.app p) (r' : y = s) :
      (⟨a,t,r,y,j⟩ : Presentation (f.app p)) = ⟨a,t,r,s,e⟩ := by cases r'; rfl
  exact aux _ ((change f p).obj (h.relabel ⟨a,t,r,s,e⟩)).value k

theorem forward (i : Presentation p) : h.relabel ((change f p).obj i) = i :=
  h.one (h.back _)

theorem arrow_eq {a b c d : Presentation p} (s : a = c) (t : b = d)
    (g : (presentations p).Hom a b) (k : (presentations p).Hom c d)
    (u : HEq g.val k.val) : HEq g k := by
  cases s
  cases t
  exact heq_of_eq (Subtype.ext (eq_of_heq u))

theorem left : Bar.seq (change f p) h.inverse = Bar.ident (presentations p) :=
  Bar.fun_ext h.forward fun a b _ => arrow_eq (h.forward a) (h.forward b) _ _ HEq.rfl

theorem right : Bar.seq h.inverse (change f p) = Bar.ident (presentations (f.app p)) :=
  Bar.fun_ext h.back fun a b _ => arrow_eq (h.back a) (h.back b) _ _ HEq.rfl

end
end WeakUnits.Theta.Positive.PureSite.Term.Naming
