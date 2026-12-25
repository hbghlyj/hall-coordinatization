module

public import HallCoordinatization
import Mathlib.Tactic

/-!
# Proved solution

The declarations have the same statements as in `Challenge.lean`. The final commands print the
axioms used, which should be only `propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

universe u v w

namespace HallCoordinatization

/-- **Converse half.** The coordinate plane over every planar ternary ring is an affine plane. -/
theorem affinePlane_coordinatePlane (R : Type u) [PlanarTernaryRing R] :
    AffinePlane (R × R) (CoordLine R) :=
  affinePlane_aux R

/-- **Hall's coordinatization theorem** (affine form). Every affine plane with a coordinate
frame is coordinatized by a planar ternary ring, compatibly with the frame. -/
theorem exists_coordinatization {P : Type u} {L : Type v} [Membership P L] [AffinePlane P L]
    (F : Frame P L) :
    ∃ (R : Type u) (_ : PlanarTernaryRing R), Nonempty (Coordinatization F R) :=
  exists_coordinatization_aux F

/-- **Uniqueness.** Two coordinatizations of the same framed plane differ by a unique
isomorphism of planar ternary rings that intertwines their point maps. -/
theorem coordinatization_unique {P : Type u} {L : Type v} [Membership P L] {F : Frame P L}
    {R : Type*} {S : Type*} [PlanarTernaryRing R] [PlanarTernaryRing S]
    (c : Coordinatization F R) (c' : Coordinatization F S) :
    ∃! φ : R ≃ S, φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ x m k, φ (PlanarTernaryRing.T x m k) = PlanarTernaryRing.T (φ x) (φ m) (φ k)) ∧
      ∀ p : P, c'.point p = (φ (c.point p).1, φ (c.point p).2) := by
  let e : PlaneIso (R × R) (CoordLine R) (S × S) (CoordLine S) :=
    { point := c.point.symm.trans c'.point
      line := c.line.symm.trans c'.line
      mem_iff := fun p l => by
        obtain ⟨p, rfl⟩ := c.point.surjective p
        obtain ⟨l, rfl⟩ := c.line.surjective l
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rw [c.mem_iff, c'.mem_iff] }
  obtain ⟨φ, h0, h1, hT, hp⟩ := exists_ringEquiv e
    (by change c'.point (c.point.symm _) = _
        rw [← c.map_origin, Equiv.symm_apply_apply, c'.map_origin])
    (by change c'.point (c.point.symm _) = _
        rw [← c.map_unit, Equiv.symm_apply_apply, c'.map_unit])
    (by change c'.line (c.line.symm _) = _
        rw [← c.map_xAxis, Equiv.symm_apply_apply, c'.map_xAxis])
    (by change c'.line (c.line.symm _) = _
        rw [← c.map_yAxis, Equiv.symm_apply_apply, c'.map_yAxis])
  have hp' : ∀ p : P, c'.point p = (φ (c.point p).1, φ (c.point p).2) := by
    intro p
    rw [← hp (c.point p)]
    change _ = c'.point (c.point.symm _)
    rw [Equiv.symm_apply_apply]
  refine ⟨φ, ⟨h0, h1, hT, hp'⟩, ?_⟩
  rintro χ ⟨-, -, -, hχ⟩
  ext x
  have := (hχ (c.point.symm (x, x))).symm.trans (hp' _)
  rw [Equiv.apply_symm_apply] at this
  exact congrArg Prod.fst this

/-- **Characterization.** An incidence structure is an affine plane if and only if it is
isomorphic to the coordinate plane over some planar ternary ring. -/
theorem affinePlane_iff_exists_planarTernaryRing {P : Type u} {L : Type v} [Membership P L] :
    AffinePlane P L ↔ ∃ (R : Type u) (_ : PlanarTernaryRing R),
      Nonempty (PlaneIso P L (R × R) (CoordLine R)) := by
  constructor
  · intro h
    obtain ⟨F⟩ := nonempty_frame (P := P) (L := L)
    obtain ⟨R, hR, ⟨c⟩⟩ := exists_coordinatization_aux F
    exact ⟨R, hR, ⟨c.toPlaneIso⟩⟩
  · rintro ⟨R, hR, ⟨e⟩⟩
    exact e.affinePlane (affinePlane_aux R)

end HallCoordinatization

#print axioms HallCoordinatization.affinePlane_coordinatePlane
#print axioms HallCoordinatization.exists_coordinatization
#print axioms HallCoordinatization.coordinatization_unique
#print axioms HallCoordinatization.affinePlane_iff_exists_planarTernaryRing
