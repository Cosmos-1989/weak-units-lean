module
public import WeakUnits.HorizontalThetaLine

@[expose] public section

/-! # The injective replacement of a vertically fibrant simplicial space admits a retraction -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

def identify (X : Space.{0} 1) : Hom (read (present X)) X := ⟨fun x => x,res X⟩

def forget (g : Hom A (read (present X))) : Hom A X := g.comp (identify X)

theorem indexed_forget (g : Hom A (read (present X))) :
    indexed (forget g) = decode g := rfl

def project (v : Hom (read S) X) : Transform S (present X) where
  val x := ⟨fun t => v.app (p := (x.len,())) t,fun s t => by
    refine Eq.trans ?_ (v.nat (Op.ident (n := 1) (x.len,())) (Coordinates.simplex s) t)
    exact congrArg v.app (congrArg ((S.obj x).act s) (S.ident t)).symm⟩
  natural {x y _} b t := (congrArg v.app ((S.obj x).ident ((S.act b).app t)).symm).trans
    (v.nat (pair (Coordinates.simplex b.outer)) (Delta.ident _) t)

theorem retract {i : Transform (present X) S} {g : Hom (read S) X}
    (e : (encode i).comp g = Hom.id X) :
    i.thenMap (project g) = Transform.id (present X) :=
  Transform.ext fun x n t => app_eq (n := 1) (p := (x.len,())) (k := n) e t

open Theta.SmallObject.Replacement (unit model fibrant on_kan)

theorem retraction (a : Fibrant X) :
    ∃ r : Transform (model (present X)) (present X),
      (unit (present X)).thenMap r = Transform.id (present X) := by
  let u := unit (present X)
  have k (x : (theta 1).Obj) : KanObject ((present X).obj x) :=
    kan_axis (Rows.fibrant a x.len)
  have m : Mono (encode u) :=
    fun p l => Theta.Positive.Entire.Fill.mono (Theta.SmallObject.Replacement.tests (theta 1))
      (present X) (line p.1) l
  have d (j) : Invertible (Rows.level (encode u) j) :=
    hom_equiv (on_kan k (line j))
  obtain ⟨g,e⟩ := small_layerwise m d a (Hom.id X)
  exact ⟨project g,retract e⟩

theorem injective (a : Fibrant X) : InjectiveFibrant (present X) := by
  obtain ⟨r,e⟩ := retraction a
  intro A B i m w u
  obtain ⟨g,l⟩ := Theta.SmallObject.Replacement.fibrant (present X) i m w (u.thenMap (unit _))
  exact ⟨g.thenMap r,(congrArg (fun s => Transform.thenMap s r) l).trans
    (congrArg (Transform.thenMap u) e)⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
