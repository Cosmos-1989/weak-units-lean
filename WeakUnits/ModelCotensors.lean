module
public import WeakUnits.DiagramWeakDetection
public import WeakUnits.KanMonos
public import WeakUnits.CotensorSquare

@[expose] public section

/-! # Cotensors by arbitrary simplicial sets in the full subcategory of models -/

namespace WeakUnits.Theta.Positive.Parameters
open Site SmallObject Entire
open Pasting (Simp Arrow Map simplex HEquiv TrivialFibration)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {X Y Z T : Pre C} {K L : Simp}
  {m k n : Nat}

def name (f : Transform (X.tensor K) T) : Map K (X.maps T) where
  app t :=
    { val x :=
        { app u := (f.val x).app (u.1,K.act u.2 t)
          natural a u := (congrArg (fun z => (f.val x).app ((X.obj x).act a u.1,z))
            (K.comp a u.2 t).symm).trans ((f.val x).natural a (u.1,K.act u.2 t)) }
      natural g u := f.natural g (u.1,K.act u.2 t) }
  natural a t := Transform.ext fun x _ u =>
    congrArg (fun z => (f.val x).app (u.1,z)) (K.comp u.2 a t)

def applyName (f : Map K (X.maps T)) : Transform (X.tensor K) T where
  val x :=
    { app u := ((f.app u.2).val x).app (u.1,Arrow.ident _)
      natural := by
        intro i j a u
        exact (congrArg (fun z : Transform (X.tensor (simplex i)) T =>
          (z.val x).app (m := i) ((X.obj x).act a u.1,Arrow.ident i))
          (f.natural a u.2)).trans (((f.app u.2).val x).natural a (u.1,Arrow.ident _)) }
  natural g u := (f.app u.2).natural g (u.1,Arrow.ident _)

theorem recovery (f : Transform (X.tensor K) T) : applyName (name f) = f :=
  Transform.ext fun x _ u => congrArg (fun z => (f.val x).app (u.1,z)) (K.ident u.2)

theorem assigned (f : Map K (X.maps T)) : name (applyName f) = f :=
  Pasting.Map.ext fun t => Transform.ext fun x i u =>
    congrArg (fun z : Transform (X.tensor (simplex i)) T =>
      (z.val x).app (m := i) (u.1,Arrow.ident i)) (f.natural u.2 t)

theorem extend {i : Transform X Y} (h : TrivialFibration (i.into T)) (K : Simp) :
    Extends i (T.cotensor K) := by
  intro f
  obtain ⟨g,e⟩ := h.lift_map (name (Cotensor.evaluate f))
  refine ⟨Cotensor.transpose (applyName g),?_⟩
  have q : (i.tensor K).thenMap (applyName g) = Cotensor.evaluate f :=
    (congrArg applyName e).trans (recovery _)
  refine Eq.trans ?_ ((congrArg Cotensor.transpose q).trans (Cotensor.left f))
  exact Transform.ext fun x _ t => Pasting.Map.ext fun a =>
    congrArg (fun z => ((applyName g).val x).app (z,a.1)) ((i.val x).natural a.2 t).symm

theorem injective (h : InjectiveFibrant T) (K : Simp) : InjectiveFibrant (T.cotensor K) := by
  apply (Pasting.injective_iff _).mp
  intro X Y i m w
  have v := (ObjectKan.characterization i).mpr w T h
  exact extend ((Pasting.KanFibration.trivial_iff (Entire.kan m h)).mpr v) K

theorem cotensor (P : Theory M) (h : M T) (K : Simp) : M (T.cotensor K) :=
  P.criterion (injective (P.fibrant h) K) fun j => extend (P.valid h j) K

end
end WeakUnits.Theta.Positive.Parameters
