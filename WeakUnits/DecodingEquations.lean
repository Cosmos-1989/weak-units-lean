module
public import WeakUnits.DecodingInner
public import WeakUnits.FiniteTowerMaps

@[expose] public section

/-! # Inverse equations for decoding a layer of the positive nerve -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {A : Layer S} {L : Layer T} {h : d < w}
    {J : Cat} {W : Wide J} {X Y : Shape J} {x y : J.Obj} {a b c : B}
    {N : System A.next W} {M : System L.next W}
    (u : Map f (extend h N) (extend h M))
theorem map_ext {F : System S W} {G : System T W} {p q : Map f F G}
    (e : ∀ x a v, (p.atShape x).val a v = (q.atShape x).val a v) : p = q := by
  have eq : p.atShape = q.atShape := funext fun x => Step.ext (e x)
  cases p
  cases q
  dsimp only at eq
  cases eq
  rfl

theorem reconstruct : String.extendMap (p := outer u) (inner u) h = u := by
  apply map_ext
  intro X a r
  exact (String.ext (vertex u r) (component u r)).symm

variable (h : d < w) (p : Step f A L) (q : Map p.next N M)

theorem object_roundtrip : outer (String.extendMap (p := p) q h) = p :=
  Step.ext (fun _ _ => rfl)

theorem hom_roundtrip : inner (String.extendMap (p := p) q h) = q := by
  apply map_ext
  intro x Q s
  apply bead_one (N := M)
  exact (bead (String.extendMap (p := p) q h) s).symm.trans (String.bead_map q s)

theorem outer_eq {p p' : Step f A L}
    {q : Map p.next N M} {q' : Map p'.next N M}
    (e : String.extendMap (p := p) q h = String.extendMap (p := p') q' h) : p = p' :=
  (object_roundtrip h p q).symm.trans ((congrArg outer e).trans (object_roundtrip h p' q'))

end
end WeakUnits.Cells.Native.Decoding
