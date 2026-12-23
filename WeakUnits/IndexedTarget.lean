module
public import WeakUnits.IncomingResolution
public import WeakUnits.VerticalInclusion
public import WeakUnits.LabelSpace

@[expose] public section

/-! # Set and simplicial presheaves varying over a small category -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

/-- The diagram index is the opposite of J. -/
structure Source (J : Category.{0,0}) (C : Cat) where
  obj : J.Obj → SetPre C
  res : ∀ {a b}, J.Hom a b → NatMap (obj b) (obj a)
  one : ∀ {a x} (s : (obj a).obj x), (res (J.one a)).app s = s
  mul : ∀ {a b c x} (i : J.Hom a b) (j : J.Hom b c) (s : (obj c).obj x),
    (res i).app ((res j).app s) = (res (J.mul i j)).app s

structure Target (J : Category.{0,0}) (C : Cat) where
  obj : J.Obj → Pre C
  res : ∀ {a b}, J.Hom a b → Transform (obj b) (obj a)
  one : ∀ {a x n} (s : ((obj a).obj x).obj n), ((res (J.one a)).val x).app s = s
  mul : ∀ {a b c x n} (i : J.Hom a b) (j : J.Hom b c) (s : ((obj c).obj x).obj n),
    ((res i).val x).app (((res j).val x).app s) = ((res (J.mul i j)).val x).app s

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

structure SourceMap (L M : Source J C) where
  val : ∀ a, NatMap (L.obj a) (M.obj a)
  natural : ∀ {a b x} (i : J.Hom a b) (s : (L.obj b).obj x),
    (val a).app ((L.res i).app s) = (M.res i).app ((val b).app s)

structure Change (R T : Target J C) where
  val : ∀ a, Transform (R.obj a) (T.obj a)
  natural : ∀ {a b x n} (i : J.Hom a b) (s : ((R.obj b).obj x).obj n),
    ((val a).val x).app (((R.res i).val x).app s) =
      ((T.res i).val x).app (((val b).val x).app s)

def Injective (T : Target J C) : Prop :=
  ∀ {R S : Target J C} (i : Change R S),
    (∀ a x n, Function.Injective (@((i.val a).val x).app n)) →
    (∀ a x, VerticalTest ((i.val a).val x)) →
    ∀ f : Change R T, ∃ g : Change S T, ∀ a x n (s : ((R.obj a).obj x).obj n),
      ((g.val a).val x).app (((i.val a).val x).app s) = ((f.val a).val x).app s

namespace Target

def row (T : Target J C) (x : C.Obj) : Diagram J :=
  ⟨fun a => (T.obj a).obj x,fun i => (T.res i).val x,T.one,T.mul⟩

def atSlice (T : Target J C) (a : J.Obj) (f : C.hom x y) :
    (Incoming.over (T.row y) a).NatMap (Incoming.over (T.row x) a) :=
  ⟨fun p => (T.obj p.src).act f,fun i t => ((T.res i.val).natural f t).symm⟩

def resolved (T : Target J C) : Target J C where
  obj a :=
    { obj := fun x => (Incoming.resolution (T.row x)).obj a
      act := fun f => (T.atSlice a f).onLimit
      ident := fun _ => Cone.ext fun p _ => (T.obj p.first.src).ident _
      comp := fun f g _ => Cone.ext fun p _ => (T.obj p.first.src).comp f g _ }
  res i := ⟨fun x => (Incoming.resolution (T.row x)).res i,fun _ _ => rfl⟩
  one := fun {_ x _} t => (Incoming.resolution (T.row x)).unit t
  mul := fun {_ _ _ x _} i j t => (Incoming.resolution (T.row x)).comp i j t

def unit (T : Target J C) : Change T T.resolved where
  val a :=
    { val := fun x => Incoming.insert (T.row x) a
      natural := fun f t => Cone.ext fun p v =>
        (congrArg ((T.res p.first.arrow).val _).app
          (((T.obj a).act f).natural v t).symm).trans
            ((T.res p.first.arrow).natural f _) }
  natural := fun {_ _ x _} i t => (Incoming.unit (T.row x)).natural i t

structure Splitting (T : Target J C) where
  map : Change T.resolved T
  retract : ∀ {a x n} (s : ((T.obj a).obj x).obj n),
    ((map.val a).val x).app (((T.unit.val a).val x).app s) = s

theorem splits (h : Injective T) : Nonempty T.Splitting := by
  have l (a x) := Incoming.mono (T.row x) a
  obtain ⟨g,e⟩ := h T.unit l
    (fun a x => (Incoming.weak (T.row x) a).vertical (l a x))
    ⟨fun _ => ⟨fun _ => Pasting.identity _,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact ⟨⟨g,fun s => e _ _ _ s⟩⟩

end Target

end WeakUnits.Theta.Indexed
