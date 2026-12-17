module
public import WeakUnits.ComputadSegal

@[expose] public section

/-! # Extending a labelling in a single simplicial degree -/
namespace WeakUnits.Theta
open Site

variable {C : Cat} {X : Pre C} {L K : SetPre C} {A : Part L} {m : Nat}

def Site.NatMap.fromVertices (p : NatMap K (X.level 0)) : Transform K.const X where
  val x := {
    app := fun {n} t => (X.obj x).constant (p.app t) n
    natural := fun u _ => ((X.obj x).constant_natural _ u).symm }
  natural f t := (congrArg (fun u => (X.obj _).constant u _) (p.natural f t)).trans
    ((X.act f).natural _ _).symm

theorem Site.NatMap.at_vertices (p : NatMap K (X.level 0)) : p.fromVertices.level 0 = p :=
  NatMap.ext fun {x} _ => (X.obj x).constant_zero _

theorem Transform.fromVertices_level (a : Transform K.const X) :
    Site.NatMap.fromVertices (K := K) (X := X) (a.level 0) = a :=
  Transform.ext fun _ {_} t => ((a.val _).natural (Pasting.Arrow.drop _) t).symm

def Site.Label.flatten (p : Label (full K) L) : NatMap K L :=
  ⟨fun s => p.val s trivial,fun f s => p.natural f s trivial⟩

theorem Site.extend_level (t : Pasting.TrivialFibration (restrictMap X (top A)))
    (p : NatMap A.asPre (X.level m)) :
    ∃ q : NatMap L (X.level m), A.embed.seq q = p := by
  obtain ⟨c⟩ := t.contracts
  let l := p.onPart.post (X.simplex m).to
  let b : Label (full L) (power X (Pasting.full (Pasting.simplex m))) := c.sectionMap.app l
  have e : b.restr (top A) = l := c.right l
  refine ⟨b.flatten.seq (X.simplex m).inv,NatMap.ext ?_⟩
  intro x a
  exact (congrArg (X.simplex m).inv.app (Label.at_eq e a.val a.property)).trans
    ((X.simplex m).left (p.app a))

def Site.discretePoints {D : Type} (p : D → K.obj C.pt) : NatMap (discrete C D) K where
  app := fun {x} d => K.res (C.last x) (p d)
  natural f d := (congrArg (fun g => K.res g (p d)) (C.unique (C.mul f (C.last _))).symm).trans
    (K.comp _ _ _).symm

theorem Site.discretePoints_at {D : Type} (p : D → K.obj C.pt) (d : D) :
    (discretePoints p).app (x := C.pt) d = p d :=
  (congrArg (fun g => K.res g (p d)) (C.unique (C.unit _)).symm).trans (K.ident _)

end WeakUnits.Theta
