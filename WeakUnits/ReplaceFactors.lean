module
public import WeakUnits.IndexBijection

@[expose] public section

/-! # Changing a family of output coordinates by individual equivalences -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Families
open Coordinates (joint)
variable {I J : Type} {E : I → Simp} {F : J → Simp}
noncomputable section

def Replaces (f g : Map K X) :=
  ∃ r : Map X X, HEquiv r ∧ Nonempty (Homotopy (f.thenMap r) g)

theorem unchanged (f : Map K X) : Replaces f f :=
  ⟨identity _,Coordinates.identity X,
    ⟨⟨fun t _ => f.app t,fun u t _ => f.natural u t,fun _ => rfl,fun _ => rfl⟩⟩⟩

theorem replace_via {p q : Map L X} (k : TrivialFibration p) (h : HEquiv q) (v : Map K L) :
    Replaces (v.thenMap p) (v.thenMap q) := by
  obtain ⟨s⟩ := k.contracts
  have e : HEquiv s.sectionMap :=
    HEquiv.cancel_right (HEquiv.of_contract s)
      (HEquiv.transport (.of_eq (Map.ext s.right).symm) (Coordinates.identity _))
  have a : Homotopy (p.thenMap s.sectionMap) (identity L) := ⟨s.run,s.natural,s.start,s.finish⟩
  exact ⟨s.sectionMap.thenMap q,e.comp h,⟨(a.pre v).post q⟩⟩

theorem replace_all {f g : Map K (pi E)} (k : ∀ i, KanObject (E i))
    (e : ∀ i, Replaces (f.thenMap (atCoord E i)) (g.thenMap (atCoord E i)))
    (w : HEquiv f) : HEquiv g := by
  let r i := (e i).choose
  have t : HEquiv (map r) := equiv (fun i => (e i).choose_spec.1) k k
  let h i := Classical.choice (e i).choose_spec.2
  refine HEquiv.transport (.step ?_) (w.comp t)
  exact ⟨fun x u i => (h i).run x u,fun u x v => funext fun i => (h i).natural u x v,
    fun x => funext fun i => (h i).start x,fun x => funext fun i => (h i).finish x⟩

end
end Families
end WeakUnits.Pasting
