module
public import WeakUnits.Suspension

@[expose] public section

/-! # Horizontal and globular cores in the wreath product -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

theorem inert_single (S : Support C) {f : Hom (susp x) X}
    (k : (Support.wreathSystem S).inert f) :
    ∃ j : Fin X.len, ∃ g : C.hom x (X.slot j), S.inert g ∧ edge j g = f := by
  obtain ⟨j,u⟩ := Support.Ordinal.covers k.1 (0 : Fin 1)
  refine ⟨j,f.inner _ _ u,k.2 _ _ u,Hom.ext (Arrow.ext ?_) ?_⟩
  · intro a h
    have e := Support.Ordinal.pos k.1 u
    exact (congrArg (· + a) e).trans (k.1 a h).symm
  intro i t h g
  obtain rfl := edge_unique _ h
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

abbrev Columns (X : Shape C) := ∀ j, Part (yo (C := C) (X.slot j))

def allColumns (X : Shape C) : Columns X := fun _ => full _
noncomputable def coreColumns (S : Support C) (X : Shape C) : Columns X := fun i =>
  S.core (X.slot i)

noncomputable def atVertex (Y : Shape C) (i : Nat) (hi : i ≤ X.len) : Hom Y X := mul ((wreath C).last Y) (vertex X i hi)

theorem before_vertex (f : Hom Z Y) (i hi) :
    mul f (atVertex (X := X) Y i hi) = atVertex Z i hi := by
  unfold atVertex
  erw [← assoc]
  exact congrArg (fun a => mul a _) ((wreath C).unique _)

def cover (R : Columns X) : Part (yo (C := wreath C) X) where
  has := fun {Y} f => (∃ i hi, atVertex Y i hi = f) ∨
    ∃ (j : Fin X.len) (x : C.Obj) (g : C.hom x (X.slot j)), (R j).has g ∧
      ∃ a : Hom Y (susp x), mul a (edge j g) = f
  stable := by
    rintro Y Z a _ (⟨i,hi,rfl⟩|⟨j,x,g,u,b,rfl⟩)
    · exact .inl ⟨i,hi,(before_vertex a i hi).symm⟩
    exact .inr ⟨j,x,g,u,mul a b,assoc _ _ _⟩

theorem contains_vertex (R : Columns X) (p : Hom (pt C) X) : (cover R).has p := by
  rw [point_repr p]
  have t : (wreath C).last (pt C) = unit (pt C) := ((wreath C).unique _).symm
  exact .inl ⟨p.outer.first,p.outer.bound _ _,by unfold atVertex; erw [t,left]⟩

theorem contains_edge {R : Columns X} (j : Fin X.len) (g : C.hom x (X.slot j))
    (h : (R j).has g) : (cover R).has (edge j g) :=
  .inr ⟨_,_,_,h,unit _,left _⟩

theorem cover_core (S : Support C) (X : Shape C) :
    cover (coreColumns S X) = (Support.wreathSystem S).core X := by
  let W := Support.wreathSystem S
  apply Part.ext
  intro Y f
  refine Iff.trans ?_ (W.core_iff f).symm
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨j,x,g,h,a,rfl⟩)
    · exact ⟨_,_,_,pt_globe S,vertex_inert S i hi,rfl⟩
    obtain ⟨y,u,v,l,m,rfl⟩ := (S.core_iff g).mp h
    exact ⟨susp y,mul a (up u),edge j v,edge_globe l,edge_inert m,by
      change mul (mul _ _) _ = _
      erw [assoc,up_edge]⟩
  rintro ⟨x,a,b,l,k,rfl⟩
  apply (cover (coreColumns S X)).stable a
  rcases globe_cases _ l with rfl|⟨x,g,rfl⟩
  · exact contains_vertex _ b
  obtain ⟨j,u,v,rfl⟩ := inert_single S k
  exact contains_edge j u (S.coreAt v g)

theorem cover_supported (S : Support C) (X : Shape C) :
    (Support.wreathSystem S).Supported (cover (allColumns X)) := by
  let W := Support.wreathSystem S
  have basic {Y Z : Shape C} (g : Hom Y Z) (i : Hom Z X) (h : W.inert i)
      (k : (cover (allColumns X)).has i) :
      (cover (allColumns X)).has (W.embed (mul g i)) := by
    obtain ⟨_,_,_,e,_⟩ := W.least (W.spec (mul g i)).1 (W.spec (mul g i)).2.1 h
      (W.spec (mul g i)).2.2
    exact e ▸ (cover _).stable _ k
  rintro Y _ (⟨i,hi,rfl⟩|⟨j,x,g,_,a,rfl⟩)
  · exact basic _ _ (vertex_inert S _ _) (contains_vertex _ _)
  erw [← up_column,← assoc]
  exact basic _ (column X j) (edge_inert (S.inert_id _)) (contains_edge _ _ trivial)

theorem core_sub (S : Support C) (X : Shape C) :
    Below ((Support.wreathSystem S).core X) (cover (allColumns X)) := by
  rw [← cover_core]
  rintro Y f (h|⟨j,x,g,_,u⟩)
  · exact .inl h
  exact .inr ⟨j,x,g,trivial,u⟩

theorem horizontal_strict (k : StrictSegal (Support.wreathSystem S) K) (X : Shape C) :
    UniqueOn K (cover (allColumns X)) (full _) := by
  let W := Support.wreathSystem S
  let d : Height W := ⟨fun _ => True,fun _ _ => trivial,fun _ _ => trivial⟩
  have r : W.Region (W.core X) (cover (allColumns X)) :=
    ⟨W.core_supported _,cover_supported S X,core_sub S X,fun _ h => h.1⟩
  have t : d.StrictBelow K := fun x _ => k x
  exact UniqueOn.cancel (top _) (r.strict fun _ p => d.proper_strict t trivial p.ng) (k X)

end WeakUnits.Theta.Strings
