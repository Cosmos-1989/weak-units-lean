module
public import WeakUnits.VerticalFibration

@[expose] public section

/-! # Mapping spaces represented by labels in each vertical degree -/
namespace WeakUnits.Theta.Site
open Pasting (Arrow Simp Map PartialMap Sub)
variable {C : Cat} {X K : SetPre C} {A B : Part X} {T R : Pre C}
    {P : Simp} {U V : Sub P} {z : C.Obj}

def space (A : Part X) (T : Pre C) : Simp where
  obj n := Label A (T.level n)
  act u p := Label.post p (T.operator u)
  ident _ := Label.ext fun _ _ => (T.obj _).ident _
  comp u v _ := Label.ext fun _ _ => (T.obj _).comp u v _

def select (T : Pre C) (h : Below A B) : Map (space B T) (space A T) :=
  ⟨fun p => Label.restr p h,fun _ _ => rfl⟩

def applyMap (A : Part X) (a : Transform T R) : Map (space A T) (space A R) :=
  ⟨fun {n} p => Label.post p (a.level n),fun u _ => Label.ext fun _ _ => (a.val _).natural u _⟩

namespace Label

def point (a : Label (full (yo z)) K) : K.obj z := a.val (C.unit z) trivial

theorem repr (a : Label (full (yo z)) K) {x} (f : C.hom x z) :
    K.res f a.point = a.val f trivial :=
  (a.natural f _ trivial).symm.trans (a.congr _ _ (C.right f))

theorem full_label (a : Label (full (yo z)) K) : (yoneda K a.point).label = a :=
  Label.ext fun f _ => a.repr f

theorem point_yo (t : K.obj z) : (yoneda K t).label.point = t := K.ident t

def unpack (p : PartialMap U (space A T)) : Label A (power T U) where
  val s h :=
    { val := fun t k => Label.val (p.val t k) s h
      natural := fun u t k => Label.at_eq (p.natural u t k) s h }
  natural f s h := PartialMap.ext fun t k => Label.natural (p.val t k) f s h

def pack (p : Label A (power T U)) : PartialMap U (space A T) :=
  ⟨p.atParam,p.param_natural⟩

theorem unpack_pack (p : Label A (power T U)) : unpack p.pack = p := rfl
theorem pack_unpack (p : PartialMap U (space A T)) : (unpack p).pack = p := rfl

end Label

theorem select_lifts (T : Pre C) (h : Below A B) (i : Pasting.Below U V) :
    Pasting.Lifts (select T h) i ↔ Lifts (test T i) h := by
  constructor
  · intro s a b e
    obtain ⟨p,l,r⟩ := s b.pack a.pack (congrArg Label.pack e.symm)
    exact ⟨Label.unpack p,congrArg Label.unpack r,congrArg Label.unpack l⟩
  intro s a b e
  obtain ⟨p,l,r⟩ := s (Label.unpack b) (Label.unpack a) (congrArg Label.unpack e.symm)
  exact ⟨p.pack,congrArg Label.pack r,congrArg Label.pack l⟩

theorem select_fib (fib : InjectiveFibrant T) (h : Below A B) :
    Pasting.KanFibration (select T h) :=
  fun i k => (select_lifts _ _ _).mpr (Cross.lift fib h i k)

theorem Exact.select_trivial (k : Exact T A B) :
    Pasting.TrivialFibration (select T k.choose) :=
  fun i => (select_lifts _ _ _).mpr (k.choose_spec i)

def bottom (X : SetPre C) : Part X := ⟨fun _ => False,fun _ _ h => h⟩

theorem space_kan (fib : InjectiveFibrant T) (A : Part X) :
    Pasting.KanObject (space A T) := by
  intro P U V i u a
  have h : Below (bottom X) A := fun _ g => False.elim g
  obtain ⟨d,_,t⟩ := Cross.lift fib h i u
    ⟨fun _ g => False.elim g,fun _ _ g => False.elim g⟩ (Label.unpack a)
    (Label.ext fun _ g => False.elim g)
  exact ⟨d.pack,congrArg Label.pack t⟩

def evaluate (T : Pre C) (A : Part (yo z)) : Map (T.obj z) (space A T) :=
  ⟨fun {n} t => (yoneda (T.level n) t).label.restr (top A),
    fun u t => Label.ext fun f _ => (T.act f).natural u t⟩

theorem evaluate_lifts (T : Pre C) (A : Part (yo z)) (i : Pasting.Below U V)
    (l : Lifts (test T i) (top A)) : Pasting.Lifts (evaluate T A) i := by
  intro a b e
  let p := (yoneda (power T U) (x := z) a).label
  have eq : (Label.unpack b).post (test T i) = p.restr (top A) :=
    congrArg Label.unpack e.symm
  obtain ⟨w,j,k⟩ := l _ p eq
  refine ⟨w.point,(congrArg Label.point k).trans ((power T U).ident (x := z) a),?_⟩
  exact congrArg Label.pack ((congrArg (fun v => Label.restr v (top A)) w.full_label).trans j)

theorem evaluate_fib (fib : InjectiveFibrant T) (A : Part (yo z)) :
    Pasting.KanFibration (evaluate T A) :=
  fun i u => evaluate_lifts _ _ _ (Cross.lift fib _ i u)

theorem Exact.evaluate_trivial {A : Part (yo z)} (k : Exact T A (full _)) :
    Pasting.TrivialFibration (evaluate T A) :=
  fun i => evaluate_lifts _ _ _ (k.choose_spec i)

theorem object_kan (fib : InjectiveFibrant T) (z) : Pasting.KanObject (T.obj z) :=
  Pasting.KanFibration.domain (evaluate_fib fib (full (yo z))) (space_kan fib _)

end WeakUnits.Theta.Site
