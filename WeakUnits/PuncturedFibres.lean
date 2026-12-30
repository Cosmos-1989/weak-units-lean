module
public import WeakUnits.CoproductKanTest
public import WeakUnits.PuncturedBoundary

@[expose] public section

/-! # Relative fibres over old sections and over arbitrary active sections -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}
open Pasting (KanTest SimpIso HEquiv discrete)
open Pasting.Fillers (terminate)
open Pasting.Families (sum tag tag_test)

def trace (s : X.obj x) : Simp where
  obj n := ¬ A.has s → Simplex (Join.sub I (D.through s)) n
  act u t h := thenMap (ordinalOp u) (t h)
  ident _ := rfl
  comp _ _ _ := rfl

def old (s : X.obj x) (a : A.has s) : SimpIso (D.trace s) (discrete Unit) where
  to := terminate _
  inv := ⟨fun _ h => (h a).elim,fun _ _ => funext fun h => (h a).elim⟩
  left _ := funext fun h => (h a).elim
  right _ := rfl

def activeTrace (s : X.obj x) (h : ¬ A.has s) :
    SimpIso (D.trace s) (Join.Nerves.simp (Join.sub I (D.through s))) where
  to := ⟨fun t => t h,fun _ _ => rfl⟩
  inv := ⟨fun t _ => t,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

include H in
theorem trace_test (c : Join.Conical I) (s : X.obj x) : KanTest (terminate (D.trace s)) := by
  by_cases h : A.has s
  · exact KanTest.of_equiv (HEquiv.of_iso (D.old s h))
  exact KanTest.comp (KanTest.of_equiv (HEquiv.of_iso (D.activeTrace s h)))
    ((Pasting.Shape.contractible_iff _).mp (Join.Nerves.conical (D.fibre H c s h)))

def resub (f : C.hom x y) (s : X.obj y) :
    Map (Join.sub I (D.through s)) (Join.sub I (D.through (X.res f s))) :=
  ⟨fun t => ⟨t.val,D.restrict f s t.property⟩,fun h => h⟩

def bundle (x : C.Obj) := sum (fun s : X.obj x => D.trace s)

def reindex (f : C.hom x y) : Pasting.Map (D.bundle y) (D.bundle x) where
  app t := ⟨X.res f t.1,fun h => thenMap (t.2 fun a => h (A.stable f a)) (D.resub f t.1)⟩
  natural _ _ := rfl

theorem bundle_ext {D : Presentation S A I} {u v : (D.bundle x).obj n}
    (e : u.1 = v.1)
    (r : ∀ (h : ¬ A.has u.1) (k : ¬ A.has v.1) j,
      ((u.2 h).app j).val = ((v.2 k).app j).val) : u = v := by
  rcases u with ⟨s,u⟩
  rcases v with ⟨t,v⟩
  change s = t at e
  subst t
  exact congrArg (Sigma.mk s) (funext fun h => map_eq fun j => Subtype.ext (r h h j))

def relative : Pre C where
  obj := D.bundle
  act := D.reindex
  ident t := bundle_ext (X.ident t.1) fun _ _ _ => rfl
  comp f g t := bundle_ext (X.comp f g t.1) fun _ _ _ => rfl

def project : Transform D.relative X.const :=
  ⟨fun _ => tag _,fun _ _ => rfl⟩

include H in
theorem weak (c : Join.Conical I) (x : C.Obj) : KanTest (D.project.val x) :=
  tag_test (fun s => D.trace_test H c s)

end
end WeakUnits.Theta.Presentation
