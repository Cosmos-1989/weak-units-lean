module
public import WeakUnits.PositiveHomEquivalences
public import WeakUnits.PathObjectKan

@[expose] public section

/-! # Path diagrams on positive sites and their endpoint equivalences -/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

open Pasting (functions simplex)
open Pasting.PathObject (path ev)
open Pasting.Functions (post)
open Pasting.Cylinder (const)

def paths (Q : Space W) : Space W where
  obj x := path (Q.obj x)
  act f h := post (simplex 1) (Q.act f h)
  ident _ := Pasting.Map.ext fun _ => Q.ident _
  comp f g a b _ := Pasting.Map.ext fun _ => Q.comp f g a b _

def endpoint (Q : Space W) (i : Fin 2) : Mor (paths Q) Q :=
  ⟨fun _ => ev _ i,fun _ _ _ => rfl⟩

theorem endpoint_weak (k : Fibrant Q) (i : Fin 2) : (endpoint Q i).Weak := by
  intro x
  have f := (Pasting.PathObject.test _).mp (Probes.object_kan k x)
  exact HEquiv.of_trivial (Pasting.Skeleta.trivial_iff.mpr fun n =>
    (Pasting.PathObject.lifts _ _).mpr (f i n))

def transpose (s : (P.maps Q).obj 1) : Mor P (paths Q) where
  val x :=
    { app := fun t =>
        { app := fun a => (s.val x).app ((P.obj x).act a.2 t,a.1)
          natural := fun u a =>
            (congrArg (fun z => (s.val x).app (z,u.comp a.1)) ((P.obj x).comp u a.2 t).symm).trans
              ((s.val x).natural u ((P.obj x).act a.2 t,a.1)) }
      natural := fun u t => Pasting.Map.ext fun a =>
        congrArg (fun z => (s.val x).app (z,a.1)) ((P.obj x).comp a.2 u t) }
  natural f h t := Pasting.Map.ext fun a =>
    (congrArg (fun z => (s.val _).app (z,a.1)) ((P.act f h).natural a.2 t).symm).trans
      (s.natural f h ((P.obj _).act a.2 t,a.1))

def evaluate (f : Mor P (paths Q)) : (P.maps Q).obj 1 where
  val x :=
    { app := fun t => ((f.val x).app t.1).app (t.2,Arrow.ident _)
      natural := by
        intro m n u t
        exact (congrArg (fun z : (path (Q.obj x)).obj m => z.app (m := m)
          (u.comp t.2,Arrow.ident m)) ((f.val x).natural u t.1)).trans
          (((f.val x).app t.1).natural u (t.2,Arrow.ident n)) }
  natural := fun {x y n} g h t => congrArg (fun z : (path (Q.obj x)).obj n =>
    z.app (m := n) (t.2,Arrow.ident n)) (f.natural g h t.1)

theorem restored (f : Mor P (paths Q)) : transpose (evaluate f) = f :=
  Mor.ext fun x _ t => Pasting.Map.ext fun {m} a =>
    congrArg (fun z : (path (Q.obj x)).obj m =>
      z.app (m := m) (a.1,Arrow.ident m)) ((f.val x).natural a.2 t)

theorem read (s : (P.maps Q).obj 1) (i) :
    (transpose s).seq (endpoint Q i) = Mor.forget (Pasting.Arc.atEnd s i) :=
  Mor.ext fun x n v => congrArg (fun z => (s.val x).app (m := n) (z,const i n)) ((P.obj x).ident v)

theorem fibrant (k : Fibrant Q) : Fibrant (paths Q) := by
  intro P R a i l b
  obtain ⟨t⟩ := Pasting.TrivialFibration.contracts (k.strong a i l)
  let u := t.sectionMap.app (evaluate b)
  refine ⟨transpose u,?_⟩
  refine Eq.trans ?_ ((congrArg transpose (t.right (evaluate b))).trans (restored b))
  exact Mor.ext fun x n r => Pasting.Map.ext fun v =>
    congrArg (fun z => (u.val x).app (z,v.1)) ((a.val x).natural v.2 r).symm

end
end WeakUnits.Theta.Positive.GlobeTest
