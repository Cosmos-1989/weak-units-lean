module
public import WeakUnits.ChartDescent
public import WeakUnits.ThetaCollapseDrop
public import WeakUnits.JoinTransfer

@[expose] public section

/-!
# Active factorizations over a principal arrow

The indexing preorder records the non-globular, nondegenerate presentations.
Thinness is needed on these presentations only. A section of arbitrary shape
is first reduced by its split epimorphism. This recovers both the uniqueness
of its lift to a fixed presentation and the initial object of its category
of factorizations, unless the reduced shape is a globe.
-/
namespace WeakUnits.Theta
open Site
open CutMaps (Thin)
open Collapse (Nondegenerate)
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}

/-- A labelling preserving nondegeneracy of all sections has exactly
the same collapse as the underlying map to its source. -/
def Preserves (S : Support C) {z} (a : X.obj z) : Prop :=
  ∀ {x} (f : C.hom x z), Nondegenerate S (yo z) f → Nondegenerate S X (X.res f a)

theorem same_collapse (H : Collapse C S) {x y z} {a : X.obj z}
    (P : Preserves (X := X) S a) {p : C.hom x y} {b : X.obj y}
    (hp : Split p) (hb : Nondegenerate S X b) (f : C.hom x z)
    (e : X.res f a = X.res p b) :
    ∃ d : C.hom y z, C.mul p d = f ∧ X.res d a = b := by
  obtain ⟨w,q,d,hq,hd,r⟩ := Collapse.decompose (S := S) (X := yo z) f
  change C.mul q d = f at r
  subst f
  obtain ⟨rfl,u,v⟩ := H.unique hp hq hb (P d hd) (e.symm.trans (X.comp q d a).symm)
  cases eq_of_heq u
  exact ⟨d,rfl,(eq_of_heq v).symm⟩

/-- A bounded diagram of proper presentations. The hypotheses concern
nondegenerate sections and maps of shapes, before taking nerves. -/
structure Presentation (S : Support C) (A : Part X) (I : Thin) where
  rank : I.Obj → Nat
  depth : Nat
  bound : ∀ i, rank i < depth
  order : ∀ i j, I.le i j → i = j ∨ rank j < rank i
  src : I.Obj → C.Obj
  label : ∀ i, X.obj (src i)
  nonglobe : ∀ i, ¬ S.globe (src i)
  preserves : ∀ i, Preserves (X := X) S (label i)
  boundary : ∀ i {x} (f : C.hom x (src i)), A.has (X.res f (label i)) ↔ ¬ S.active f
  refines : ∀ i j, I.le i j ↔ ∃ d, X.res d (label j) = label i
  thin : ∀ i {x} (b : X.obj x), Nondegenerate S X b → ¬ A.has b →
    ∀ f g : C.hom x (src i), X.res f (label i) = b → X.res g (label i) = b → f = g
  cover : ∀ {x} (b : X.obj x), Nondegenerate S X b → ¬ A.has b → ¬ S.globe x →
    ∃ i, (⟨src i,label i⟩ : Σ w, X.obj w) = ⟨x,b⟩
  initial : ∀ {x} (b : X.obj x), Nondegenerate S X b → ¬ A.has b → S.globe x →
    ∀ i, ∃ d, X.res d (label i) = b

namespace Presentation
variable (D : Presentation S A I) (H : Collapse C S)

def through {x} (s : X.obj x) (i : I.Obj) : Prop :=
  ∃ f, X.res f (D.label i) = s

include H in
theorem reduce {x y} (p : C.hom x y) (b : X.obj y) (hp : Split p)
    (hb : Nondegenerate S X b) :
    D.through (X.res p b) = D.through b := by
  funext i
  apply propext
  constructor
  · rintro ⟨f,e⟩
    obtain ⟨d,_,r⟩ := same_collapse H (D.preserves i) hp hb f e
    exact ⟨d,r⟩
  · rintro ⟨d,rfl⟩
    exact ⟨C.mul p d,(X.comp _ _ _).symm⟩

include H in
theorem unique (i : I.Obj) {x} (f g : C.hom x (D.src i))
    (out : ¬ A.has (X.res f (D.label i))) (e : X.res f (D.label i) = X.res g (D.label i)) :
    f = g := by
  obtain ⟨y,p,b,hp,hb,r⟩ := Collapse.decompose (S := S) (X := X) (X.res f (D.label i))
  obtain ⟨d,rfl,u⟩ := same_collapse H (D.preserves i) hp hb f r.symm
  obtain ⟨c,rfl,v⟩ := same_collapse H (D.preserves i) hp hb g (e.symm.trans r.symm)
  exact congrArg (C.mul p) (D.thin i b hb (fun h => out (r ▸ A.stable p h)) d c u v)

theorem cone_fibre (c : Join.Conical I) {x} (b : X.obj x)
    (hb : Nondegenerate S X b) (out : ¬ A.has b) :
    Join.Conical (Join.sub I (D.through b)) := by
  by_cases glob : S.globe x
  · apply Join.from_acyclic _ c
    have all : D.through b = fun _ => True :=
      funext fun i => propext ⟨fun _ => trivial,fun _ => D.initial b hb out glob i⟩
    rw [all]
    exact @Descent.acyclic_id I
  obtain ⟨i,h⟩ := D.cover b hb out glob
  cases h
  apply Join.conical_of_contracts
  exact ⟨⟨i,C.unit _,X.ident _⟩,.reverse (.up fun j => (D.refines i j.val).2 j.property)⟩

include H in
theorem fibre (c : Join.Conical I) {x} (s : X.obj x) (out : ¬ A.has s) :
    Join.Conical (Join.sub I (D.through s)) := by
  obtain ⟨y,p,b,hp,hb,rfl⟩ := Collapse.decompose (S := S) (X := X) s
  rw [D.reduce H p b hp hb]
  exact D.cone_fibre c b hb (fun h => out (A.stable p h))

end Presentation
end WeakUnits.Theta
