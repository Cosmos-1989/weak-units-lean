module
public import WeakUnits.PresheafIntervals
public import WeakUnits.ModelCotensors
public import WeakUnits.PositivePathDiagram

@[expose] public section

/-! # A homotopy of restricted labellings lifts to a common injectively fibrant path target -/
namespace WeakUnits.Theta.Direct
open Site Positive
noncomputable section
namespace LabelPath
variable {C D : Cat} {Y : Pre D} {T : Pre C} {i : Fun D C}

abbrev paths (T : Pre C) := T.cotensor (Pasting.simplex 1)

def endAt (T : Pre C) (e : Fin 2) : Transform (paths T) T :=
  ⟨fun _ => Pasting.PathObject.ev _ e,fun _ _ => rfl⟩

theorem weak (k : InjectiveFibrant T) (e : Fin 2) (x : C.Obj) :
    Pasting.HEquiv ((endAt T e).val x) := by
  have h := (Pasting.PathObject.test _).mp (object_kan k x)
  exact Pasting.HEquiv.of_trivial (Pasting.Skeleta.trivial_iff.mpr fun n =>
    (Pasting.PathObject.lifts _ _).mpr (h e n))

theorem endpoint (w : (Y.maps (T.pull i)).obj 1) (e : Fin 2) :
    (Cotensor.transpose (T := T.pull i) w).thenMap ((endAt T e).pull i) =
      Transform.forget (Pasting.Arc.atEnd w e) :=
  Transform.ext fun x _ a => congrArg
    (fun t => (w.val x).app (t,Pasting.Cylinder.const e _)) ((Y.obj x).ident a)

theorem lift {a b : Transform Y (T.pull i)} (k : InjectiveFibrant T)
    (l : InjectiveFibrant (T.pull i)) (h : Related a b) :
    InjectiveFibrant (paths T) ∧ ∃ p : Transform Y ((paths T).pull i),
      p.thenMap ((endAt T 0).pull i) = a ∧ p.thenMap ((endAt T 1).pull i) = b := by
  obtain ⟨w,u,v⟩ := Indexed.Stage₀.connected (Entire.mapping_kan Y l) h
  exact ⟨Parameters.injective k _,Cotensor.transpose (T := T.pull i) w,
    (endpoint w 0).trans (congrArg Transform.forget u),
    (endpoint w 1).trans (congrArg Transform.forget v)⟩

end LabelPath
end
end WeakUnits.Theta.Direct
