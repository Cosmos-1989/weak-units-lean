module
public import WeakUnits.KanMappingSpaces
public import WeakUnits.MarkedLift
public import WeakUnits.ReflectRelative

@[expose] public section

/-! # Mapping spaces and relative paths on a sieve of objects -/
namespace WeakUnits.Theta.Positive.OnSieve
open Site
open Pasting (Simp Map Arrow KanObject KanFibration HEquiv Homotopy Sub)
open Pasting.Arc (Rel atEnd)
variable {C : Cat} {X Y T : Pre C} {m n : Nat} {x y : C.Obj}

def Stable (L : C.Obj → Prop) := ∀ {x y}, C.hom x y → L y → L x

variable (L : C.Obj → Prop) (l : Stable L)

def part (X : Pre C) (x : C.Obj) : Sub (X.obj x) where
  has _ := L x
  stable _ _ h := h

def cut (l : Stable L) (X : Pre C) : Pre C where
  obj x := (part L X x).toSimp
  act f := ⟨fun t => ⟨(X.act f).app t.val,l f t.property⟩,fun u t => Subtype.ext ((X.act f).natural u t.val)⟩
  ident t := Subtype.ext (X.ident t.val)
  comp f g t := Subtype.ext (X.comp f g t.val)

def incl (X : Pre C) : Transform (cut L l X) X :=
  ⟨fun x => (part L X x).incl,fun _ _ => rfl⟩

def induced (f : Transform X Y) : Transform (cut L l X) (cut L l Y) where
  val x := ⟨fun t => ⟨(f.val x).app t.val,t.property⟩,fun u t => Subtype.ext ((f.val x).natural u t.val)⟩
  natural u t := Subtype.ext (f.natural u t.val)

theorem equivalent {f : Transform X Y} (h : ∀ x, HEquiv (f.val x)) (x) :
    HEquiv ((induced L l f).val x) :=
  Pasting.ComponentsOf.equiv (S := part L X x) (T := part L Y x) (h x)
    (fun _ a => a) (fun _ a => a) (fun _ => Iff.rfl)

theorem kan (X : Pre C) (k : InjectiveFibrant T) : KanFibration ((incl L l X).into T) :=
  Entire.kan (fun _ _ _ _ => Subtype.ext) k

theorem reflect {f : Transform X Y} (h : ∀ x, HEquiv (f.val x)) (k : InjectiveFibrant T)
    (a b : Transform Y T) (g : ∀ x, L x → a.val x = b.val x)
    (u : f.thenMap a = f.thenMap b) :
    Rel ((incl L l Y).into T) a.plain b.plain := by
  have e : ((incl L l Y).into T).app a.plain = ((incl L l Y).into T).app b.plain :=
    Transform.ext fun x _ t => congrArg (fun w => Map.app w t.1.val) (g x t.1.property)
  exact Pasting.Arc.reflect_relative (u := (incl L l X).into T)
    (f := f.into T) (g := (induced L l f).into T) (fun _ => rfl)
    (kan L l _ k) (kan L l _ k) (Entire.mapping_kan _ k) (Entire.mapping_kan _ k)
    (Entire.into_equiv h k) (Entire.into_equiv (equivalent L l h) k) e
    (.of_eq (congrArg Transform.plain u))

end WeakUnits.Theta.Positive.OnSieve
