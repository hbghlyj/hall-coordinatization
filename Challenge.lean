module

public import Mathlib.Logic.Equiv.Basic

/-!
# Hall's coordinatization theorem, from the affine incidence axioms

An abstract affine plane is a set of points and a set of lines satisfying three incidence
axioms: two points determine a line, Playfair's parallel axiom, and existence of a triangle.
No algebra is assumed. M. Hall (1943) showed that such planes are exactly the coordinate planes
over *planar ternary rings*, sets with one ternary operation `T x m k` that replaces `x * m + k`.

Four statements are advertised.

* `affinePlane_coordinatePlane`: the coordinate plane over a planar ternary ring is affine.
* `exists_coordinatization`: every affine plane with a coordinate frame is isomorphic to the
  coordinate plane over some planar ternary ring, with the frame sent to the standard frame.
* `coordinatization_unique`: two coordinatizations of the same framed plane differ by a
  unique ring isomorphism intertwining their point maps.
* `affinePlane_iff_exists_planarTernaryRing`: hence an incidence structure is an affine plane if
  and only if it is isomorphic to such a coordinate plane.

Different frames of one plane may give non-isomorphic rings; no claim is made about that.
Hall worked with projective planes; the projective statement is not formalized here.
-/

@[expose] public section

universe u v w

namespace HallCoordinatization

/-- An abstract **affine plane**: a type `P` of points and a type `L` of lines with an
incidence relation `p ∈ l`, subject only to the three classical incidence axioms. -/
class AffinePlane (P : Type u) (L : Type v) [Membership P L] : Prop where
  /-- Two distinct points lie on exactly one common line. -/
  existsUnique_line : ∀ p q : P, p ≠ q → ∃! l : L, p ∈ l ∧ q ∈ l
  /-- Playfair's axiom: through a point off `l` there is exactly one line disjoint from `l`. -/
  existsUnique_parallel : ∀ (p : P) (l : L), p ∉ l → ∃! m : L, p ∈ m ∧ ∀ x : P, x ∈ l → x ∉ m
  /-- There are three points not on a common line. -/
  exists_triangle : ∃ p q r : P, p ≠ q ∧ ¬ ∃ l : L, p ∈ l ∧ q ∈ l ∧ r ∈ l

/-- A **planar ternary ring** in the sense of M. Hall: a set with distinguished elements
`0 ≠ 1` and a ternary operation `T`, where `T x m k` plays the role of `x * m + k`. -/
class PlanarTernaryRing (R : Type u) extends Zero R, One R where
  /-- The ternary operation; `y = T x m k` is the line of slope `m` and intercept `k`. -/
  T : R → R → R → R
  zero_ne_one : (0 : R) ≠ 1
  T_zero_left : ∀ m k, T 0 m k = k
  T_zero_mid : ∀ x k, T x 0 k = k
  T_one_left : ∀ m, T 1 m 0 = m
  T_one_mid : ∀ x, T x 1 0 = x
  /-- Exactly one line of given slope passes through a given point. -/
  existsUnique_intercept : ∀ x m y, ∃! k, T x m k = y
  /-- Lines of different slopes meet in exactly one point. -/
  existsUnique_meet : ∀ m k m' k', m ≠ m' → ∃! x, T x m k = T x m' k'
  /-- Points with different abscissas lie on exactly one line `y = T x m k`. -/
  existsUnique_join : ∀ x y x' y', x ≠ x' → ∃! mk : R × R, T x mk.1 mk.2 = y ∧ T x' mk.1 mk.2 = y'

/-- The lines of the coordinate plane over `R`: the lines `x = c` and the lines `y = T x m k`. -/
inductive CoordLine (R : Type u) : Type u
  | vertical (c : R) : CoordLine R
  | slope (m k : R) : CoordLine R

/-- Incidence in the coordinate plane, whose points are the pairs `(x, y) : R × R`. -/
def CoordLine.Incident {R : Type u} [PlanarTernaryRing R] : CoordLine R → R × R → Prop
  | .vertical c, p => p.1 = c
  | .slope m k, p => p.2 = PlanarTernaryRing.T p.1 m k

instance {R : Type u} [PlanarTernaryRing R] : Membership (R × R) (CoordLine R) :=
  ⟨CoordLine.Incident⟩

/-- An isomorphism of incidence structures: bijections on points and on lines that
preserve and reflect incidence. -/
structure PlaneIso (P : Type*) (L : Type*) (P' : Type*) (L' : Type*)
    [Membership P L] [Membership P' L'] where
  /-- The bijection on points. -/
  point : P ≃ P'
  /-- The bijection on lines. -/
  line : L ≃ L'
  mem_iff : ∀ (p : P) (l : L), point p ∈ line l ↔ p ∈ l

/-- A coordinate frame: two distinct axes through an origin, and a unit point on neither axis. -/
structure Frame (P : Type u) (L : Type v) [Membership P L] where
  /-- The origin. -/
  origin : P
  /-- The unit point. -/
  unit : P
  /-- The first axis. -/
  xAxis : L
  /-- The second axis. -/
  yAxis : L
  axes_ne : xAxis ≠ yAxis
  origin_mem_xAxis : origin ∈ xAxis
  origin_mem_yAxis : origin ∈ yAxis
  unit_notMem_xAxis : unit ∉ xAxis
  unit_notMem_yAxis : unit ∉ yAxis

/-- A coordinatization of a framed plane by `R`: an isomorphism onto the coordinate plane
over `R` taking the origin to `(0, 0)`, the unit point to `(1, 1)`, and the axes to
`y = 0` and `x = 0`. -/
structure Coordinatization {P : Type u} {L : Type v} [Membership P L] (F : Frame P L)
    (R : Type w) [PlanarTernaryRing R] extends PlaneIso P L (R × R) (CoordLine R) where
  map_origin : point F.origin = (0, 0)
  map_unit : point F.unit = (1, 1)
  map_xAxis : line F.xAxis = .slope 0 0
  map_yAxis : line F.yAxis = .vertical 0

/-- **Converse half.** The coordinate plane over every planar ternary ring is an affine plane. -/
theorem affinePlane_coordinatePlane (R : Type u) [PlanarTernaryRing R] :
    AffinePlane (R × R) (CoordLine R) := by
  sorry

/-- **Hall's coordinatization theorem** (affine form). Every affine plane with a coordinate
frame is coordinatized by a planar ternary ring, compatibly with the frame. -/
theorem exists_coordinatization {P : Type u} {L : Type v} [Membership P L] [AffinePlane P L]
    (F : Frame P L) :
    ∃ (R : Type u) (_ : PlanarTernaryRing R), Nonempty (Coordinatization F R) := by
  sorry

/-- **Uniqueness.** Two coordinatizations of the same framed plane differ by a unique
isomorphism of planar ternary rings that intertwines their point maps. -/
theorem coordinatization_unique {P : Type u} {L : Type v} [Membership P L] {F : Frame P L}
    {R : Type*} {S : Type*} [PlanarTernaryRing R] [PlanarTernaryRing S]
    (c : Coordinatization F R) (c' : Coordinatization F S) :
    ∃! φ : R ≃ S, φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ x m k, φ (PlanarTernaryRing.T x m k) = PlanarTernaryRing.T (φ x) (φ m) (φ k)) ∧
      ∀ p : P, c'.point p = (φ (c.point p).1, φ (c.point p).2) := by
  sorry

/-- **Characterization.** An incidence structure is an affine plane if and only if it is
isomorphic to the coordinate plane over some planar ternary ring. -/
theorem affinePlane_iff_exists_planarTernaryRing {P : Type u} {L : Type v} [Membership P L] :
    AffinePlane P L ↔ ∃ (R : Type u) (_ : PlanarTernaryRing R),
      Nonempty (PlaneIso P L (R × R) (CoordLine R)) := by
  sorry

end HallCoordinatization
