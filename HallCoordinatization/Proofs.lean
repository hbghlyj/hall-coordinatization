module

public import HallCoordinatization.Defs
import Mathlib.Tactic

/-!
# Proof of the coordinatization theorem

Sections: the coordinate plane is affine; parallelism; construction of the ring from a frame;
uniqueness; transport of the axioms along isomorphisms.
-/

@[expose] public section

universe u v w

namespace HallCoordinatization

open PlanarTernaryRing

section CoordinatePlane

variable {R : Type u} [PlanarTernaryRing R]

theorem mem_vertical {p : R × R} {c : R} : p ∈ CoordLine.vertical c ↔ p.1 = c := Iff.rfl

theorem mem_slope {p : R × R} {m k : R} : p ∈ CoordLine.slope m k ↔ p.2 = T p.1 m k := Iff.rfl

/-- The coordinate plane over a planar ternary ring satisfies the affine axioms. -/
theorem affinePlane_aux (R : Type u) [PlanarTernaryRing R] :
    AffinePlane (R × R) (CoordLine R) where
  existsUnique_line := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · subst hx
      refine ⟨.vertical x, ⟨rfl, rfl⟩, ?_⟩
      rintro (c | ⟨m, k⟩) ⟨h1, h2⟩
      · exact congrArg _ (mem_vertical.1 h1).symm
      · have h2' : y' = T x m k := mem_slope.1 h2
        have h1' : y = T x m k := mem_slope.1 h1
        exact absurd (congrArg (Prod.mk x) (h1'.trans h2'.symm)) hne
    · obtain ⟨⟨m, k⟩, ⟨h1, h2⟩, hu⟩ := existsUnique_join x y x' y' hx
      refine ⟨.slope m k, ⟨h1.symm, h2.symm⟩, ?_⟩
      rintro (c | ⟨m', k'⟩) ⟨h3, h4⟩
      · exact absurd ((mem_vertical.1 h3).trans (mem_vertical.1 h4).symm) hx
      · have := hu (m', k') ⟨(mem_slope.1 h3).symm, (mem_slope.1 h4).symm⟩
        rw [Prod.mk.injEq] at this
        rw [this.1, this.2]
  existsUnique_parallel := by
    rintro ⟨a, b⟩ (c | ⟨m, k⟩) hp
    · refine ⟨.vertical a, ⟨rfl, fun x hx hx' => hp ?_⟩, ?_⟩
      · exact (mem_vertical.1 hx').symm.trans (mem_vertical.1 hx)
      · rintro (c' | ⟨m', k'⟩) ⟨h1, h2⟩
        · exact congrArg _ (mem_vertical.1 h1).symm
        · exact absurd (mem_slope.2 rfl) (h2 (c, T c m' k') rfl)
    · obtain ⟨k', hk', hu⟩ := existsUnique_intercept a m b
      refine ⟨.slope m k', ⟨hk'.symm, fun x hx hx' => hp ?_⟩, ?_⟩
      · have : k = k' := (existsUnique_intercept x.1 m x.2).unique
          (mem_slope.1 hx).symm (mem_slope.1 hx').symm
        subst this
        exact hk'.symm
      · rintro (c' | ⟨m', k''⟩) ⟨h1, h2⟩
        · exact absurd (mem_vertical.2 rfl) (h2 (c', T c' m k) rfl)
        · by_cases hm : m = m'
          · subst hm
            rw [hu k'' (mem_slope.1 h1).symm]
          · obtain ⟨x, hx, -⟩ := existsUnique_meet m k m' k'' hm
            exact absurd (mem_slope.2 hx) (h2 (x, T x m k) rfl)
  exists_triangle := by
    refine ⟨(0, 0), (1, 0), (0, 1), fun h => zero_ne_one (congrArg Prod.fst h), ?_⟩
    rintro ⟨c | ⟨m, k⟩, h1, h2, h3⟩
    · exact zero_ne_one ((mem_vertical.1 h1).trans (mem_vertical.1 h2).symm)
    · have h1 := mem_slope.1 h1
      have h3 := mem_slope.1 h3
      simp only [T_zero_left] at h1 h3
      exact zero_ne_one (h1.trans h3.symm)

end CoordinatePlane

section Parallel

variable {P : Type u} {L : Type v} [Membership P L]

variable (P) in
/-- Two lines are parallel when they are equal or have no common point. -/
def Par (l m : L) : Prop := l = m ∨ ∀ x : P, x ∈ l → x ∉ m

theorem Par.symm {l m : L} (h : Par P l m) : Par P m l :=
  h.elim (fun h => .inl h.symm) fun h => .inr fun x hx hx' => h x hx' hx

theorem Par.eq_of_mem {l m : L} {p : P} (h : Par P l m) (hl : p ∈ l) (hm : p ∈ m) : l = m :=
  h.resolve_right fun h => h p hl hm

theorem exists_mem_of_not_par {l m : L} (h : ¬ Par P l m) : ∃ p : P, p ∈ l ∧ p ∈ m := by
  by_contra hc
  exact h (.inr fun x hx hx' => hc ⟨x, hx, hx'⟩)

variable [AffinePlane P L]

theorem line_eq {p q : P} (h : p ≠ q) {l m : L} (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ m)
    (h4 : q ∈ m) : l = m :=
  (AffinePlane.existsUnique_line p q h).unique ⟨h1, h2⟩ ⟨h3, h4⟩

theorem point_eq {l m : L} (h : ¬ Par P l m) {p q : P} (h1 : p ∈ l) (h2 : p ∈ m) (h3 : q ∈ l)
    (h4 : q ∈ m) : p = q := by
  by_contra hne
  exact h (.inl (line_eq hne h1 h3 h2 h4))

theorem exists_par (p : P) (l : L) : ∃ m : L, p ∈ m ∧ Par P m l := by
  by_cases h : p ∈ l
  · exact ⟨l, h, .inl rfl⟩
  · obtain ⟨m, ⟨h1, h2⟩, -⟩ := AffinePlane.existsUnique_parallel p l h
    exact ⟨m, h1, .inr fun x hx hx' => h2 x hx' hx⟩

theorem par_unique {p : P} {l m m' : L} (h1 : p ∈ m) (h2 : Par P m l) (h3 : p ∈ m')
    (h4 : Par P m' l) : m = m' := by
  by_cases h : p ∈ l
  · exact (h2.eq_of_mem h1 h).trans (h4.eq_of_mem h3 h).symm
  · refine (AffinePlane.existsUnique_parallel p l h).unique ⟨h1, ?_⟩ ⟨h3, ?_⟩
    · exact h2.symm.resolve_left fun e => h (e ▸ h1)
    · exact h4.symm.resolve_left fun e => h (e ▸ h3)

theorem Par.trans {l m n : L} (h : Par P l m) (h' : Par P m n) : Par P l n := by
  by_cases hx : ∃ x : P, x ∈ l ∧ x ∈ n
  · obtain ⟨x, h1, h2⟩ := hx
    exact .inl (par_unique h1 h h2 h'.symm)
  · exact .inr fun x h1 h2 => hx ⟨x, h1, h2⟩

/-- Projection onto the line `d` along the direction of a line `a` not parallel to `d`. -/
theorem exists_proj (d a : L) (h : ¬ Par P d a) :
    ∃ f : P → {p : P // p ∈ d}, (∀ x : {p : P // p ∈ d}, f x.1 = x) ∧
      ∀ p q, f p = f q ↔ ∃ m : L, p ∈ m ∧ q ∈ m ∧ Par P m a := by
  have key : ∀ p : P, ∃ x : {p : P // p ∈ d}, ∃ m : L, p ∈ m ∧ x.1 ∈ m ∧ Par P m a := by
    intro p
    obtain ⟨m, h1, h2⟩ := exists_par p a
    obtain ⟨x, h3, h4⟩ := exists_mem_of_not_par (P := P) (l := m) (m := d)
      fun hh => h (hh.symm.trans h2)
    exact ⟨⟨x, h4⟩, m, h1, h3, h2⟩
  have uniq : ∀ (x y : {p : P // p ∈ d}) (m : L), x.1 ∈ m → y.1 ∈ m → Par P m a → x = y :=
    fun x y m h1 h2 h3 => Subtype.ext
      (point_eq (fun hh => h (hh.symm.trans h3)) h1 x.2 h2 y.2)
  choose f g h1 h2 h3 using key
  refine ⟨f, fun x => uniq _ _ (g x.1) (h2 _) (h1 _) (h3 _), fun p q => ⟨fun e => ?_, ?_⟩⟩
  · refine ⟨g p, h1 p, ?_, h3 p⟩
    have : g p = g q := par_unique (h2 p) (h3 p) (e ▸ h2 q) (h3 q)
    exact this ▸ h1 q
  · rintro ⟨m, hp, hq, hm⟩
    have e1 : g p = m := par_unique (h1 p) (h3 p) hp hm
    have e2 : g q = m := par_unique (h1 q) (h3 q) hq hm
    exact uniq _ _ m (e1 ▸ h2 p) (e2 ▸ h2 q) hm

end Parallel

section Construction

variable {P : Type u} {L : Type v} [Membership P L] [AffinePlane P L]

/-- The construction of a planar ternary ring from a framed affine plane. Coordinates are the
points of the diagonal, the line joining the origin to the unit point. -/
theorem exists_coordinatization_aux (F : Frame P L) :
    ∃ (R : Type u) (_ : PlanarTernaryRing R), Nonempty (Coordinatization F R) := by
  classical
  obtain ⟨O, I, a, b, hab, hOa, hOb, hIa, hIb⟩ := F
  have hOI : O ≠ I := fun h => hIa (h ▸ hOa)
  obtain ⟨d, ⟨hOd, hId⟩, -⟩ := AffinePlane.existsUnique_line (L := L) O I hOI
  have hda : ¬ Par P d a := fun h => hIa (h.eq_of_mem hOd hOa ▸ hId)
  have hdb : ¬ Par P d b := fun h => hIb (h.eq_of_mem hOd hOb ▸ hId)
  have hab' : ¬ Par P a b := fun h => hab (h.eq_of_mem hOa hOb)
  obtain ⟨X, Xd, hX⟩ := exists_proj d b hdb
  obtain ⟨Y, Yd, hY⟩ := exists_proj d a hda
  let R := {p : P // p ∈ d}
  let o : R := ⟨O, hOd⟩
  let i : R := ⟨I, hId⟩
  have hoi : o ≠ i := fun h => hOI (congrArg Subtype.val h)
  have XO : X O = o := Xd o
  have YO : Y O = o := Yd o
  have XI : X I = i := Xd i
  have YI : Y I = i := Yd i
  -- points are determined by their coordinates
  have inj : ∀ p q, X p = X q → Y p = Y q → p = q := by
    intro p q h1 h2
    obtain ⟨m, m1, m2, m3⟩ := (hX p q).1 h1
    obtain ⟨n, n1, n2, n3⟩ := (hY p q).1 h2
    exact point_eq (fun h => hab' (n3.symm.trans (h.symm.trans m3))) m1 n1 m2 n2
  have surj : ∀ x y : R, ∃ p, X p = x ∧ Y p = y := by
    intro x y
    obtain ⟨m, m1, m2⟩ := exists_par x.1 b
    obtain ⟨n, n1, n2⟩ := exists_par y.1 a
    obtain ⟨p, p1, p2⟩ := exists_mem_of_not_par (P := P) (l := m) (m := n)
      fun h => hab' (n2.symm.trans (h.symm.trans m2))
    exact ⟨p, ((hX p x.1).2 ⟨m, p1, m1, m2⟩).trans (Xd x),
      ((hY p y.1).2 ⟨n, p2, n1, n2⟩).trans (Yd y)⟩
  choose pt ptX ptY using surj
  have pt_eta : ∀ p, pt (X p) (Y p) = p := fun p => inj _ _ (ptX _ _) (ptY _ _)
  -- vertical and horizontal lines
  have vert : ∀ {l : L}, Par P l b → ∀ {p q : P}, p ∈ l → (q ∈ l ↔ X q = X p) := by
    intro l hl p q hp
    refine ⟨fun hq => (hX q p).2 ⟨l, hq, hp, hl⟩, fun h => ?_⟩
    obtain ⟨m, m1, m2, m3⟩ := (hX q p).1 h
    exact par_unique m2 m3 hp hl ▸ m1
  have horiz : ∀ {l : L}, Par P l a → ∀ {p q : P}, p ∈ l → (q ∈ l ↔ Y q = Y p) := by
    intro l hl p q hp
    refine ⟨fun hq => (hY q p).2 ⟨l, hq, hp, hl⟩, fun h => ?_⟩
    obtain ⟨m, m1, m2, m3⟩ := (hY q p).1 h
    exact par_unique m2 m3 hp hl ▸ m1
  -- non-vertical lines meet every vertical line exactly once
  have cross : ∀ {l : L}, ¬ Par P l b → ∀ x : R, ∃ p, p ∈ l ∧ X p = x := by
    intro l hl x
    obtain ⟨m, m1, m2⟩ := exists_par x.1 b
    obtain ⟨p, p1, p2⟩ := exists_mem_of_not_par (P := P) (l := l) (m := m)
      fun h => hl (h.trans m2)
    exact ⟨p, p1, ((vert m2 m1).1 p2).trans (Xd x)⟩
  have cross_inj : ∀ {l : L}, ¬ Par P l b → ∀ {p q : P}, p ∈ l → q ∈ l → X p = X q → p = q := by
    intro l hl p q hp hq h
    obtain ⟨m, m1, m2, m3⟩ := (hX p q).1 h
    exact point_eq (fun h' => hl (h'.trans m3)) hp m1 hq m2
  have nonvert : ∀ {l : L} {p q : P}, p ∈ l → q ∈ l → X p ≠ X q → ¬ Par P l b :=
    fun hp hq hne h => hne ((vert h hq).1 hp)
  -- the line of slope `m` and intercept `k`
  have hline : ∀ m k : R, ∃ l l0 : L, pt o k ∈ l ∧ Par P l l0 ∧ O ∈ l0 ∧ pt i m ∈ l0 ∧
      ¬ Par P l0 b := by
    intro m k
    have hx : X O ≠ X (pt i m) := by rw [XO, ptX]; exact hoi
    obtain ⟨l0, ⟨h1, h2⟩, -⟩ := AffinePlane.existsUnique_line (L := L) O (pt i m)
      fun h => hx (congrArg X h)
    obtain ⟨l, h3, h4⟩ := exists_par (pt o k) l0
    exact ⟨l, l0, h3, h4, h1, h2, nonvert h1 h2 hx⟩
  choose ln l0 ln_int ln_par l0_O l0_m l0_nv using hline
  have ln_nv : ∀ m k, ¬ Par P (ln m k) b := fun m k h => l0_nv m k ((ln_par m k).symm.trans h)
  have ln_eq : ∀ {l l' : L} {m k : R}, pt o k ∈ l → O ∈ l' → pt i m ∈ l' → Par P l l' →
      l = ln m k := by
    intro l l' m k h1 h2 h3 h4
    have hne : O ≠ pt i m := fun h => hoi (by rw [← XO, h, ptX])
    have e : l' = l0 m k := line_eq hne h2 h3 (l0_O m k) (l0_m m k)
    exact par_unique h1 h4 (ln_int m k) (e ▸ ln_par m k)
  have ln_surj : ∀ l : L, ¬ Par P l b → ∃ m k, l = ln m k := by
    intro l hl
    obtain ⟨p, p1, p2⟩ := cross hl o
    obtain ⟨l', h1, h2⟩ := exists_par O l
    obtain ⟨q, q1, q2⟩ := cross (l := l') (fun h => hl (h2.symm.trans h)) i
    refine ⟨Y q, Y p, ln_eq (l' := l') ?_ h1 ?_ h2.symm⟩
    · rw [← p2, pt_eta]; exact p1
    · rw [← q2, pt_eta]; exact q1
  have slope_eq : ∀ {m k m' k'}, Par P (ln m k) (ln m' k') → m = m' := by
    intro m k m' k' h
    have h1 : Par P (l0 m k) (l0 m' k') := ((ln_par m k).symm.trans h).trans (ln_par m' k')
    have h2 := h1.eq_of_mem (l0_O m k) (l0_O m' k')
    have h3 : pt i m = pt i m' :=
      cross_inj (l0_nv m k) (l0_m m k) (h2 ▸ l0_m m' k') (by rw [ptX, ptX])
    rw [← ptY i m, h3, ptY]
  choose cr cr_mem cr_X using fun m k x => cross (ln_nv m k) x
  let t : R → R → R → R := fun x m k => Y (cr m k x)
  have mem_ln : ∀ p m k, p ∈ ln m k ↔ Y p = t (X p) m k := by
    intro p m k
    constructor
    · intro h
      exact congrArg Y (cross_inj (ln_nv m k) h (cr_mem m k (X p)) (cr_X _ _ _).symm)
    · intro h
      rw [inj p (cr m k (X p)) (cr_X _ _ _).symm h]
      exact cr_mem _ _ _
  have mem_ln' : ∀ x y m k, pt x y ∈ ln m k ↔ t x m k = y := by
    intro x y m k
    rw [mem_ln, ptX, ptY, eq_comm]
  have int_inj : ∀ {m k k'}, ln m k = ln m k' → k = k' := by
    intro m k k' h
    have h3 : pt o k = pt o k' :=
      cross_inj (ln_nv m k) (ln_int m k) (h ▸ ln_int m k') (by rw [ptX, ptX])
    rw [← ptY o k, h3, ptY]
  have pt_oo : pt o o = O := inj _ _ (by rw [ptX, XO]) (by rw [ptY, YO])
  have pt_ii : pt i i = I := inj _ _ (by rw [ptX, XI]) (by rw [ptY, YI])
  have pt_diag : ∀ x : R, pt x x = x.1 := fun x =>
    inj _ _ (by rw [ptX, Xd]) (by rw [ptY, Yd])
  have hline_a : a = ln o o :=
    ln_eq (l' := a) (by rw [pt_oo]; exact hOa) hOa
      ((horiz (.inl rfl) hOa).2 (by rw [ptY, YO])) (.inl rfl)
  let ring : PlanarTernaryRing R :=
    { zero := o
      one := i
      T := t
      zero_ne_one := hoi
      T_zero_left := fun m k => (mem_ln' o k m k).1 (ln_int m k)
      T_zero_mid := by
        intro x k
        obtain ⟨l, h1, h2⟩ := exists_par (pt o k) a
        have e : l = ln o k := ln_eq (l' := a) h1 hOa
          ((horiz (.inl rfl) hOa).2 (by rw [ptY, YO])) h2
        exact (mem_ln' x k o k).1 (e ▸ (horiz h2 h1).2 (by rw [ptY, ptY]))
      T_one_left := by
        intro m
        have h : l0 m o = ln m o :=
          ln_eq (by rw [pt_oo]; exact l0_O m o) (l0_O m o) (l0_m m o) (.inl rfl)
        exact (mem_ln' i m m o).1 (h ▸ l0_m m o)
      T_one_mid := by
        intro x
        have h : d = ln i o :=
          ln_eq (l' := d) (by rw [pt_oo]; exact hOd) hOd (by rw [pt_ii]; exact hId) (.inl rfl)
        exact (mem_ln' x x i o).1 (by rw [pt_diag, ← h]; exact x.2)
      existsUnique_intercept := by
        intro x m y
        obtain ⟨l, h1, h2⟩ := exists_par (pt x y) (ln m o)
        obtain ⟨m', k, rfl⟩ := ln_surj l fun h => ln_nv m o (h2.symm.trans h)
        obtain rfl := slope_eq h2
        refine ⟨k, (mem_ln' _ _ _ _).1 h1, fun k' hk' => ?_⟩
        have h3 := (mem_ln' _ _ _ _).2 hk'
        have h4 : Par P (ln m' k') (ln m' o) :=
          ((ln_par m' k').trans (.inl (line_eq (fun h => hoi (by rw [← XO, h, ptX]))
            (l0_O m' k') (l0_m m' k') (l0_O m' o) (l0_m m' o)))).trans (ln_par m' o).symm
        exact int_inj (par_unique h3 h4 h1 h2)
      existsUnique_meet := by
        intro m k m' k' hm
        have hn : ¬ Par P (ln m k) (ln m' k') := fun h => hm (slope_eq h)
        obtain ⟨p, p1, p2⟩ := exists_mem_of_not_par hn
        refine ⟨X p, ((mem_ln _ _ _).1 p1).symm.trans ((mem_ln _ _ _).1 p2), fun x hx => ?_⟩
        have h1 := (mem_ln' x (t x m k) m k).2 rfl
        have h2 := (mem_ln' x (t x m k) m' k').2 hx.symm
        rw [← point_eq hn h1 h2 p1 p2, ptX]
      existsUnique_join := by
        intro x y x' y' hx
        have hX' : X (pt x y) ≠ X (pt x' y') := by rw [ptX, ptX]; exact hx
        have hne : pt x y ≠ pt x' y' := fun h => hX' (congrArg X h)
        obtain ⟨l, ⟨h1, h2⟩, -⟩ := AffinePlane.existsUnique_line (L := L) _ _ hne
        obtain ⟨m, k, rfl⟩ := ln_surj l (nonvert h1 h2 hX')
        refine ⟨(m, k), ⟨(mem_ln' _ _ _ _).1 h1, (mem_ln' _ _ _ _).1 h2⟩, ?_⟩
        rintro ⟨m', k'⟩ ⟨h3, h4⟩
        have e := line_eq hne ((mem_ln' _ _ _ _).2 h3) ((mem_ln' _ _ _ _).2 h4) h1 h2
        obtain rfl := slope_eq (.inl e)
        obtain rfl := int_inj e
        rfl }
  -- the coordinate maps
  choose vl vl_mem vl_par using fun x : R => exists_par (P := P) x.1 b
  have mem_vl : ∀ p x, p ∈ vl x ↔ X p = x := by
    intro p x
    rw [vert (vl_par x) (vl_mem x), Xd]
  let g : CoordLine R → L := fun c => match c with
    | .vertical c => vl c
    | .slope m k => ln m k
  have g_mem : ∀ p c, p ∈ g c ↔ ((X p, Y p) : R × R) ∈ c := by
    rintro p (c | ⟨m, k⟩)
    · exact mem_vl p c
    · exact mem_ln p m k
  have g_bij : Function.Bijective g := by
    constructor
    · rintro (c | ⟨m, k⟩) (c' | ⟨m', k'⟩) h
      · have h : vl c = vl c' := h
        have := (mem_vl c.1 c').1 (h ▸ vl_mem c)
        rw [Xd] at this
        rw [this]
      · have h : vl c = ln m' k' := h
        exact absurd (h ▸ vl_par c) (ln_nv m' k')
      · have h : ln m k = vl c' := h
        exact absurd (h ▸ vl_par c') (ln_nv m k)
      · have h : ln m k = ln m' k' := h
        obtain rfl := slope_eq (.inl h)
        rw [int_inj h]
    · intro l
      by_cases hl : Par P l b
      · obtain ⟨p, p1, p2⟩ := exists_mem_of_not_par (P := P) (l := l) (m := d)
          fun h => hdb (h.symm.trans hl)
        exact ⟨.vertical ⟨p, p2⟩, par_unique (vl_mem ⟨p, p2⟩) (vl_par _) p1 hl⟩
      · obtain ⟨m, k, h⟩ := ln_surj l hl
        exact ⟨.slope m k, h.symm⟩
  let gE := Equiv.ofBijective g g_bij
  refine ⟨R, ring, ⟨{
    point := ⟨fun p => (X p, Y p), fun z => pt z.1 z.2, pt_eta,
      fun z => Prod.ext (ptX _ _) (ptY _ _)⟩
    line := gE.symm
    mem_iff := ?_
    map_origin := Prod.ext XO YO
    map_unit := Prod.ext XI YI
    map_xAxis := ?_
    map_yAxis := ?_ }⟩⟩
  · intro p l
    obtain ⟨c, rfl⟩ := gE.surjective l
    rw [Equiv.symm_apply_apply]
    exact (g_mem p c).symm
  · exact (Equiv.symm_apply_eq gE).2 hline_a
  · exact (Equiv.symm_apply_eq gE).2 (par_unique hOb (.inl rfl) (vl_mem o) (vl_par o))

/-- Every affine plane admits a coordinate frame. -/
theorem nonempty_frame : Nonempty (Frame P L) := by
  obtain ⟨p, q, r, hpq, hr⟩ := AffinePlane.exists_triangle (P := P) (L := L)
  obtain ⟨a, ⟨hpa, hqa⟩, -⟩ := AffinePlane.existsUnique_line (L := L) p q hpq
  have hra : r ∉ a := fun h => hr ⟨a, hpa, hqa, h⟩
  have hpr : p ≠ r := fun h => hra (h ▸ hpa)
  obtain ⟨b, ⟨hpb, hrb⟩, -⟩ := AffinePlane.existsUnique_line (L := L) p r hpr
  have hab : a ≠ b := fun h => hra (h ▸ hrb)
  have hqb : q ∉ b := fun h => hr ⟨b, hpb, h, hrb⟩
  obtain ⟨a', h1, h2⟩ := exists_par r a
  obtain ⟨b', h3, h4⟩ := exists_par q b
  obtain ⟨i, i1, i2⟩ := exists_mem_of_not_par (P := P) (l := a') (m := b')
    fun h => hab ((h2.symm.trans (h.trans h4)).eq_of_mem hpa hpb)
  exact ⟨⟨p, i, a, b, hab, hpa, hpb, fun h => hra (h2.eq_of_mem i1 h ▸ h1),
    fun h => hqb (h4.eq_of_mem i2 h ▸ h3)⟩⟩

end Construction

section Uniqueness

variable {R : Type u} {S : Type v} [PlanarTernaryRing R] [PlanarTernaryRing S]

/-- An isomorphism between coordinate planes that preserves the standard frame is induced by
an isomorphism of planar ternary rings. -/
theorem exists_ringEquiv (e : PlaneIso (R × R) (CoordLine R) (S × S) (CoordLine S))
    (h0 : e.point (0, 0) = (0, 0)) (h1 : e.point (1, 1) = (1, 1))
    (hx : e.line (.slope 0 0) = .slope 0 0) (hy : e.line (.vertical 0) = .vertical 0) :
    ∃ φ : R ≃ S, φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ x m k, φ (T x m k) = T (φ x) (φ m) (φ k)) ∧
      ∀ p, e.point p = (φ p.1, φ p.2) := by
  -- lines without common points go to lines without common points
  have disj : ∀ l l', (∀ p : R × R, p ∈ l → p ∉ l') → ∀ q : S × S, q ∈ e.line l →
      q ∉ e.line l' := by
    intro l l' h q
    obtain ⟨p, rfl⟩ := e.point.surjective q
    rw [e.mem_iff, e.mem_iff]
    exact h p
  have hv : ∀ c, ∃ c', e.line (.vertical c) = .vertical c' := by
    intro c
    by_cases hc : c = 0
    · exact ⟨0, hc ▸ hy⟩
    have h := disj (.vertical c) (.vertical 0) fun p h h' =>
      hc ((mem_vertical.1 h).symm.trans (mem_vertical.1 h'))
    rw [hy] at h
    cases hl : e.line (.vertical c) with
    | vertical c' => exact ⟨c', rfl⟩
    | slope m k =>
      rw [hl] at h
      exact absurd (mem_vertical.2 rfl) (h (0, T 0 m k) rfl)
  have hs : ∀ m k k', ∀ n j n' j', e.line (.slope m k) = .slope n j →
      e.line (.slope m k') = .slope n' j' → n = n' := by
    intro m k k' n j n' j' h h'
    by_contra hn
    by_cases hk : k = k'
    · subst hk
      rw [h] at h'
      injection h' with h' _
      exact hn h'
    have hd := disj (.slope m k) (.slope m k') fun p h h' =>
      hk ((existsUnique_intercept p.1 m p.2).unique (mem_slope.1 h).symm (mem_slope.1 h').symm)
    rw [h, h'] at hd
    obtain ⟨x, hx, -⟩ := existsUnique_meet n j n' j' hn
    exact hd (x, T x n j) rfl hx
  choose φ hφ using hv
  have fst : ∀ p, (e.point p).1 = φ p.1 := by
    intro p
    have := (e.mem_iff p (.vertical p.1)).2 rfl
    rw [hφ] at this
    exact this
  have φ0 : φ 0 = 0 := by rw [← fst (0, 0), h0]
  have φ1 : φ 1 = 1 := by rw [← fst (1, 1), h1]
  have hsl : ∀ m k, ∃ n j, e.line (.slope m k) = .slope n j := by
    intro m k
    cases hl : e.line (.slope m k) with
    | slope n j => exact ⟨n, j, rfl⟩
    | vertical c =>
      have a0 := (e.mem_iff (0, T 0 m k) (.slope m k)).2 rfl
      have a1 := (e.mem_iff (1, T 1 m k) (.slope m k)).2 rfl
      rw [hl, mem_vertical, fst] at a0 a1
      exact absurd (φ0.symm.trans (a0.trans (a1.symm.trans φ1))) zero_ne_one
  have hh : ∀ k, ∃ k', e.line (.slope 0 k) = .slope 0 k' := by
    intro k
    obtain ⟨n, j, h⟩ := hsl 0 k
    obtain rfl := hs 0 k 0 n j 0 0 h hx
    exact ⟨j, h⟩
  choose ψ hψ using hh
  have snd : ∀ p, (e.point p).2 = ψ p.2 := by
    intro p
    have := (e.mem_iff p (.slope 0 p.2)).2 (T_zero_mid _ _).symm
    rw [hψ, mem_slope, T_zero_mid] at this
    exact this
  have hdiag : e.line (.slope 1 0) = .slope 1 0 := by
    have a0 := (e.mem_iff (0, 0) (.slope 1 0)).2 (T_one_mid _).symm
    have a1 := (e.mem_iff (1, 1) (.slope 1 0)).2 (T_one_mid _).symm
    rw [h0] at a0
    rw [h1] at a1
    exact ((affinePlane_aux S).existsUnique_line (0, 0) (1, 1)
      fun h => zero_ne_one (congrArg Prod.fst h)).unique ⟨a0, a1⟩
      ⟨(T_one_mid _).symm, (T_one_mid _).symm⟩
  have hψφ : ∀ x, ψ x = φ x := by
    intro x
    have := (e.mem_iff (x, x) (.slope 1 0)).2 (T_one_mid _).symm
    rw [hdiag, mem_slope, T_one_mid, fst, snd] at this
    exact this
  have hpt : ∀ p, e.point p = (φ p.1, φ p.2) := fun p =>
    Prod.ext (fst p) ((snd p).trans (hψφ _))
  have bij : Function.Bijective φ := by
    constructor
    · intro x x' h
      have : e.point (x, x) = e.point (x', x') := by rw [hpt, hpt, h]
      exact congrArg Prod.fst (e.point.injective this)
    · intro s
      obtain ⟨p, hp⟩ := e.point.surjective (s, s)
      exact ⟨p.1, by rw [← fst, hp]⟩
  have int : ∀ m k n j, e.line (.slope m k) = .slope n j → j = φ k := by
    intro m k n j h
    have := (e.mem_iff (0, k) (.slope m k)).2 (T_zero_left _ _).symm
    rw [h, hpt, mem_slope] at this
    simp only [φ0, T_zero_left] at this
    exact this.symm
  have hline : ∀ m k, e.line (.slope m k) = .slope (φ m) (φ k) := by
    intro m k
    obtain ⟨n, j, h⟩ := hsl m k
    obtain ⟨n', j', h'⟩ := hsl m 0
    obtain rfl := hs _ _ _ _ _ _ _ h h'
    have hj' := int _ _ _ _ h'
    have := (e.mem_iff (1, m) (.slope m 0)).2 (T_one_left _).symm
    rw [h', hpt, mem_slope, hj', φ0] at this
    simp only [φ1, T_one_left] at this
    rw [h, int _ _ _ _ h, this]
  refine ⟨Equiv.ofBijective φ bij, φ0, φ1, fun x m k => ?_, hpt⟩
  have := (e.mem_iff (x, T x m k) (.slope m k)).2 rfl
  rw [hline, hpt] at this
  exact this

end Uniqueness

section Transport

variable {P : Type*} {L : Type*} {P' : Type*} {L' : Type*} [Membership P L] [Membership P' L']

/-- The affine axioms are invariant under isomorphism of incidence structures. -/
theorem PlaneIso.affinePlane (e : PlaneIso P L P' L') (h : AffinePlane P' L') :
    AffinePlane P L where
  existsUnique_line p q hpq := by
    obtain ⟨l, ⟨h1, h2⟩, hu⟩ := h.existsUnique_line _ _ (e.point.injective.ne hpq)
    obtain ⟨l, rfl⟩ := e.line.surjective l
    refine ⟨l, ⟨(e.mem_iff _ _).1 h1, (e.mem_iff _ _).1 h2⟩, fun m hm => e.line.injective ?_⟩
    exact hu _ ⟨(e.mem_iff _ _).2 hm.1, (e.mem_iff _ _).2 hm.2⟩
  existsUnique_parallel p l hpl := by
    obtain ⟨m, ⟨h1, h2⟩, hu⟩ := h.existsUnique_parallel (e.point p) (e.line l)
      fun hh => hpl ((e.mem_iff _ _).1 hh)
    obtain ⟨m, rfl⟩ := e.line.surjective m
    refine ⟨m, ⟨(e.mem_iff _ _).1 h1, fun x hx hx' =>
      h2 _ ((e.mem_iff _ _).2 hx) ((e.mem_iff _ _).2 hx')⟩, fun n hn => e.line.injective ?_⟩
    refine hu _ ⟨(e.mem_iff _ _).2 hn.1, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.point.surjective y
    rw [e.mem_iff, e.mem_iff]
    exact hn.2 x
  exists_triangle := by
    obtain ⟨p, q, r, hpq, hn⟩ := h.exists_triangle
    refine ⟨e.point.symm p, e.point.symm q, e.point.symm r, e.point.symm.injective.ne hpq, ?_⟩
    rintro ⟨l, h1, h2, h3⟩
    refine hn ⟨e.line l, ?_, ?_, ?_⟩
    · simpa using (e.mem_iff _ _).2 h1
    · simpa using (e.mem_iff _ _).2 h2
    · simpa using (e.mem_iff _ _).2 h3

end Transport

end HallCoordinatization
