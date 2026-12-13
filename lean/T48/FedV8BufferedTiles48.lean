import Mathlib

/-!
# Federico v8 `lem:bufferedtiles` (v8 l.578, v9 l.582): the metric cores

Paper: "Let U be a bounded open set in a coordinate plane. Consider the maximal dyadic squares C for which
closure(5C) is inside U ... There is an absolute integer D bounding the number of their 1.2-enlargements that meet
any given 1.2-enlargement, including itself. If a compact curve lies in U at distance at least cr from its complement,
all tiles containing points at distance at most cr/2 from the curve have side length at least c'r."
Proof: "Use the maximum norm ... the distance d(p,U^c) is between 2.5l and 5.5l ... If the 1.2-enlargements of squares
with sides l,l' meet, their centers are at distance at most 0.6(l+l'). ... 2.5l <= 5.5l' + 0.6(l+l') ... Packing their
disjoint interiors within a square of side a fixed multiple of l gives the asserted bound D. ... cr/2 <= d(z,U^c) <= 6l."

Model. The plane is `ℝ × ℝ`; Mathlib's metric on it is the maximum of the coordinate distances, i.e. the paper's
maximum norm. A square of side `l` and center `p` is `closedBall p (l/2)`; its `k`-dilation about the center is
`closedBall p (k*l/2)` (so closure(5C) = `closedBall p (5*l/2)`, the 1.2-enlargement is `closedBall p (3/5*l)`), and
its interior is `ball p (l/2)`. The dyadic square of level `k` and index `(i,j)` has center `sqcenter k (i,j)` and side
`2^k` (`dsquare_eq`); its parent has level `k+1` and index `(i/2, j/2)` (`parent_dist`).

* `infDist_ge_of_closedBall_subset`, `infDist_le_of_not_subset`, `center_infDist_bounds`: admissible square with a
  non-admissible parent at max-distance `l/2` gives `5l/2 <= d(p,U^c) <= 11l/2`.
* `center_dist_of_meet`: meeting enlargements put the centers within the sum of the radii.
* `sides_comparable`: `19 l <= 61 l'`; `dyadic_ratio`, `dyadic_half_double`: dyadic sides then differ by a factor <= 2.
* `packing`: disjoint open squares of side >= a inside a closed square of half-side R number at most (2R)^2/a^2.
* `neighbour_count`, `neighbour_count_whitney`: D = 125 works.
* `tile_side_near_curve`: c' = c/12.
-/

namespace FedV8BufferedTiles48

open Metric MeasureTheory

/-! ### Distance to the complement -/

theorem infDist_ge_of_closedBall_subset {U : Set (ℝ × ℝ)} (hU : (Uᶜ).Nonempty) {p : ℝ × ℝ} {R : ℝ}
    (h : closedBall p R ⊆ U) : R ≤ infDist p Uᶜ := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨y, hy, hpy⟩ := (infDist_lt_iff hU).1 hlt
  exact hy (h (mem_closedBall.2 (by rw [dist_comm]; exact hpy.le)))

theorem infDist_le_of_not_subset {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} {R : ℝ}
    (h : ¬ closedBall p R ⊆ U) : infDist p Uᶜ ≤ R := by
  obtain ⟨y, hy, hyU⟩ := Set.not_subset.1 h
  have h1 : infDist p Uᶜ ≤ dist p y := infDist_le_dist_of_mem (show y ∈ Uᶜ from hyU)
  have h2 : dist y p ≤ R := mem_closedBall.1 hy
  rw [dist_comm] at h2
  linarith

/-- "the distance d(p,U^c) is between 2.5l and 5.5l": `hadm` is admissibility of the square (side `l`, center `p`),
`hpar` the failure of admissibility for its parent (side `2l`, center `p'`, so closure(5 parent) has half-side `5l`). -/
theorem center_infDist_bounds {U : Set (ℝ × ℝ)} (hU : (Uᶜ).Nonempty) {p p' : ℝ × ℝ} {l : ℝ}
    (hadm : closedBall p (5 * l / 2) ⊆ U) (hpar : ¬ closedBall p' (5 * l) ⊆ U)
    (hpp : dist p p' ≤ l / 2) :
    5 * l / 2 ≤ infDist p Uᶜ ∧ infDist p Uᶜ ≤ 11 * l / 2 := by
  refine ⟨infDist_ge_of_closedBall_subset hU hadm, ?_⟩
  have h1 := infDist_le_of_not_subset hpar
  have h2 : infDist p Uᶜ ≤ infDist p' Uᶜ + dist p p' := infDist_le_infDist_add_dist
  linarith

/-- "If the 1.2-enlargements of squares with sides l,l' meet, their centers are at distance at most 0.6(l+l')." -/
theorem center_dist_of_meet {p q z : ℝ × ℝ} {a b : ℝ} (hz : z ∈ closedBall p a) (hz' : z ∈ closedBall q b) :
    dist p q ≤ a + b := by
  have h := dist_triangle p z q
  rw [mem_closedBall] at hz hz'
  rw [dist_comm] at hz
  linarith

/-- "2.5l <= 5.5l' + 0.6(l+l')", i.e. `19 l <= 61 l'`. -/
theorem sides_comparable {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {l l' : ℝ}
    (hp : 5 * l / 2 ≤ infDist p Uᶜ) (hq : infDist q Uᶜ ≤ 11 * l' / 2)
    (hpq : dist p q ≤ 3 / 5 * (l + l')) : 19 * l ≤ 61 * l' := by
  have h : infDist p Uᶜ ≤ infDist q Uᶜ + dist p q := infDist_le_infDist_add_dist
  linarith

/-! ### Dyadic sides -/

theorem dyadic_ratio {a b : ℤ} (h : 19 * (2:ℝ) ^ a ≤ 61 * (2:ℝ) ^ b) : a ≤ b + 1 := by
  by_contra hab
  push_neg at hab
  have h2 : (2:ℝ) ^ (b + 2) ≤ (2:ℝ) ^ a := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (2:ℝ) ^ (b + 2) = 4 * (2:ℝ) ^ b := by
    rw [zpow_add₀ two_ne_zero, show (2:ℤ) = ((2:ℕ):ℤ) by rfl, zpow_natCast]; ring
  have hb : 0 < (2:ℝ) ^ b := zpow_pos (by norm_num) b
  rw [h3] at h2
  linarith

theorem dyadic_half_double {a b : ℤ} (h1 : 19 * (2:ℝ) ^ a ≤ 61 * (2:ℝ) ^ b)
    (h2 : 19 * (2:ℝ) ^ b ≤ 61 * (2:ℝ) ^ a) :
    (2:ℝ) ^ b / 2 ≤ (2:ℝ) ^ a ∧ (2:ℝ) ^ a ≤ 2 * (2:ℝ) ^ b := by
  have e1 : (2:ℝ) ^ (b + 1) = 2 * (2:ℝ) ^ b := by rw [zpow_add_one₀ two_ne_zero]; ring
  have e2 : (2:ℝ) ^ (a + 1) = 2 * (2:ℝ) ^ a := by rw [zpow_add_one₀ two_ne_zero]; ring
  have k1 : (2:ℝ) ^ a ≤ (2:ℝ) ^ (b + 1) := zpow_le_zpow_right₀ (by norm_num) (dyadic_ratio h1)
  have k2 : (2:ℝ) ^ b ≤ (2:ℝ) ^ (a + 1) := zpow_le_zpow_right₀ (by norm_num) (dyadic_ratio h2)
  rw [e1] at k1
  rw [e2] at k2
  constructor <;> linarith

/-- Center of the dyadic interval `[i 2^k, (i+1) 2^k]`. -/
noncomputable def dcenter (k i : ℤ) : ℝ := ((i : ℝ) + 1 / 2) * (2:ℝ) ^ k

/-- Center of the dyadic square of level `k` and index `ij`. -/
noncomputable def sqcenter (k : ℤ) (ij : ℤ × ℤ) : ℝ × ℝ := (dcenter k ij.1, dcenter k ij.2)

theorem parent_center_offset (k i : ℤ) :
    |dcenter k i - dcenter (k + 1) (i / 2)| = (2:ℝ) ^ k / 2 := by
  have hpos : 0 < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  have hk : (2:ℝ) ^ (k + 1) = 2 * (2:ℝ) ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring
  rcases Int.emod_two_eq_zero_or_one i with h | h
  · have hi : (i : ℝ) = 2 * ((i / 2 : ℤ) : ℝ) := by
      have : i = 2 * (i / 2) := by omega
      exact_mod_cast this
    have e : dcenter k i - dcenter (k + 1) (i / 2) = -((2:ℝ) ^ k / 2) := by
      unfold dcenter; rw [hk, hi]; ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
  · have hi : (i : ℝ) = 2 * ((i / 2 : ℤ) : ℝ) + 1 := by
      have : i = 2 * (i / 2) + 1 := by omega
      exact_mod_cast this
    have e : dcenter k i - dcenter (k + 1) (i / 2) = (2:ℝ) ^ k / 2 := by
      unfold dcenter; rw [hk, hi]; ring
    rw [e, abs_of_pos (by positivity)]

/-- "its parent, whose center differs from p by at most l/2" (here exactly `l/2`, `l = 2^k`, maximum norm). -/
theorem parent_dist (k : ℤ) (ij : ℤ × ℤ) :
    dist (sqcenter k ij) (sqcenter (k + 1) (ij.1 / 2, ij.2 / 2)) = (2:ℝ) ^ k / 2 := by
  simp only [sqcenter, Prod.dist_eq, Real.dist_eq, parent_center_offset, max_self]

/-- The dyadic square of level `k`, index `(i,j)` is the closed max-norm ball of radius `2^k/2` about its center. -/
theorem dsquare_eq (k : ℤ) (ij : ℤ × ℤ) :
    closedBall (sqcenter k ij) ((2:ℝ) ^ k / 2) =
      Set.Icc ((ij.1 : ℝ) * 2 ^ k) (((ij.1 : ℝ) + 1) * 2 ^ k) ×ˢ
        Set.Icc ((ij.2 : ℝ) * 2 ^ k) (((ij.2 : ℝ) + 1) * 2 ^ k) := by
  unfold sqcenter
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  unfold dcenter
  congr 1 <;> congr 1 <;> ring

/-! ### Packing -/

theorem volume_ball_prod (p : ℝ × ℝ) (r : ℝ) :
    volume (ball p r) = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
  obtain ⟨x, y⟩ := p
  rw [← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball, Real.volume_ball]

theorem volume_closedBall_prod (p : ℝ × ℝ) (r : ℝ) :
    volume (closedBall p r) = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
  obtain ⟨x, y⟩ := p
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_closedBall]

/-- "Packing their disjoint interiors within a square": `card * a^2 <= (2R)^2`. -/
theorem packing {ι : Type*} (S : Finset ι) (p : ι → ℝ × ℝ) (s : ι → ℝ) (c : ℝ × ℝ) {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hd : (S : Set ι).PairwiseDisjoint (fun i => ball (p i) (s i / 2)))
    (hs : ∀ i ∈ S, a ≤ s i)
    (hsub : ∀ i ∈ S, ball (p i) (s i / 2) ⊆ closedBall c R) :
    (S.card : ℝ) * a ^ 2 ≤ (2 * R) ^ 2 := by
  have hU : volume (⋃ i ∈ S, ball (p i) (s i / 2)) = ∑ i ∈ S, volume (ball (p i) (s i / 2)) :=
    measure_biUnion_finset hd (fun i _ => measurableSet_ball)
  have hle : volume (⋃ i ∈ S, ball (p i) (s i / 2)) ≤ volume (closedBall c R) :=
    measure_mono (Set.iUnion₂_subset hsub)
  have hterm : ∀ i ∈ S, ENNReal.ofReal (a ^ 2) ≤ volume (ball (p i) (s i / 2)) := by
    intro i hi
    have hsi := hs i hi
    rw [volume_ball_prod, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 * (s i / 2) by linarith)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hsum : ∑ i ∈ S, ENNReal.ofReal (a ^ 2) ≤ ∑ i ∈ S, volume (ball (p i) (s i / 2)) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : volume (closedBall c R) = ENNReal.ofReal ((2 * R) ^ 2) := by
    rw [volume_closedBall_prod, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 * R by linarith), sq]
  have key : (S.card : ENNReal) * ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal ((2 * R) ^ 2) := by
    calc (S.card : ENNReal) * ENNReal.ofReal (a ^ 2) ≤ ∑ i ∈ S, volume (ball (p i) (s i / 2)) := hsum
      _ = volume (⋃ i ∈ S, ball (p i) (s i / 2)) := hU.symm
      _ ≤ volume (closedBall c R) := hle
      _ = ENNReal.ofReal ((2 * R) ^ 2) := hc
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- D = 125: squares with sides in `[l/2, 2l]`, disjoint interiors, and centers within `0.6(l + side)` of `c`. -/
theorem neighbour_count {ι : Type*} (S : Finset ι) (p : ι → ℝ × ℝ) (s : ι → ℝ) (c : ℝ × ℝ) {l : ℝ}
    (hl : 0 < l)
    (hd : (S : Set ι).PairwiseDisjoint (fun i => ball (p i) (s i / 2)))
    (hs : ∀ i ∈ S, l / 2 ≤ s i ∧ s i ≤ 2 * l)
    (hmeet : ∀ i ∈ S, dist (p i) c ≤ 3 / 5 * (l + s i)) :
    S.card ≤ 125 := by
  have hsub : ∀ i ∈ S, ball (p i) (s i / 2) ⊆ closedBall c (14 / 5 * l) := by
    intro i hi x hx
    rw [mem_ball] at hx
    rw [mem_closedBall]
    have h0 := dist_triangle x (p i) c
    have h1 := hs i hi
    have h2 := hmeet i hi
    linarith
  have hp := packing S p s c (show (0:ℝ) ≤ l / 2 by linarith) (show (0:ℝ) ≤ 14 / 5 * l by linarith) hd
    (fun i hi => (hs i hi).1) hsub
  have hl2 : 0 < l ^ 2 := by positivity
  have hc : (S.card : ℝ) ≤ 3136 / 25 := by
    by_contra h
    push_neg at h
    nlinarith [mul_lt_mul_of_pos_right h hl2]
  have h126 : (S.card : ℝ) < 126 := by linarith
  have : S.card < 126 := by exact_mod_cast h126
  omega

/-- The bound D for the tiling itself: every square satisfies the admissibility bounds of
`center_infDist_bounds`, sides are powers of two, and the 1.2-enlargements meet the one of the square `(c, 2^k0)`. -/
theorem neighbour_count_whitney {ι : Type*} {U : Set (ℝ × ℝ)} (S : Finset ι) (p : ι → ℝ × ℝ) (k : ι → ℤ)
    (c : ℝ × ℝ) (k0 : ℤ)
    (hb : ∀ i ∈ S, 5 * (2:ℝ) ^ k i / 2 ≤ infDist (p i) Uᶜ ∧ infDist (p i) Uᶜ ≤ 11 * (2:ℝ) ^ k i / 2)
    (hb0 : 5 * (2:ℝ) ^ k0 / 2 ≤ infDist c Uᶜ ∧ infDist c Uᶜ ≤ 11 * (2:ℝ) ^ k0 / 2)
    (hd : (S : Set ι).PairwiseDisjoint (fun i => ball (p i) ((2:ℝ) ^ k i / 2)))
    (hmeet : ∀ i ∈ S, (closedBall (p i) (3 / 5 * (2:ℝ) ^ k i) ∩ closedBall c (3 / 5 * (2:ℝ) ^ k0)).Nonempty) :
    S.card ≤ 125 := by
  have hcen : ∀ i ∈ S, dist (p i) c ≤ 3 / 5 * ((2:ℝ) ^ k0 + (2:ℝ) ^ k i) := by
    intro i hi
    obtain ⟨z, hz1, hz2⟩ := hmeet i hi
    have := center_dist_of_meet hz1 hz2
    linarith
  refine neighbour_count S p (fun i => (2:ℝ) ^ k i) c (zpow_pos (by norm_num) k0) hd ?_ hcen
  intro i hi
  have h1 : 19 * (2:ℝ) ^ k i ≤ 61 * (2:ℝ) ^ k0 :=
    sides_comparable (hb i hi).1 hb0.2 (by have := hcen i hi; linarith)
  have h2 : 19 * (2:ℝ) ^ k0 ≤ 61 * (2:ℝ) ^ k i :=
    sides_comparable hb0.1 (hb i hi).2 (by have := hcen i hi; rw [dist_comm] at this; linarith)
  exact dyadic_half_double h1 h2

/-! ### Maximal admissible dyadic squares: disjoint interiors ("by the nesting property of dyadic squares") -/

/-- Admissible: closure(5C) inside `U`. -/
def Admissible (U : Set (ℝ × ℝ)) (k : ℤ) (ij : ℤ × ℤ) : Prop :=
  closedBall (sqcenter k ij) (5 * (2:ℝ) ^ k / 2) ⊆ U

/-- Index of the parent square (level `k+1`). -/
def parentIdx (ij : ℤ × ℤ) : ℤ × ℤ := (ij.1 / 2, ij.2 / 2)

/-- Maximal: admissible, and the parent is not. -/
def Maximal (U : Set (ℝ × ℝ)) (k : ℤ) (ij : ℤ × ℤ) : Prop :=
  Admissible U k ij ∧ ¬ Admissible U (k + 1) (parentIdx ij)

theorem dball_eq (k : ℤ) (ij : ℤ × ℤ) :
    ball (sqcenter k ij) ((2:ℝ) ^ k / 2) =
      Set.Ioo ((ij.1 : ℝ) * 2 ^ k) (((ij.1 : ℝ) + 1) * 2 ^ k) ×ˢ
        Set.Ioo ((ij.2 : ℝ) * 2 ^ k) (((ij.2 : ℝ) + 1) * 2 ^ k) := by
  unfold sqcenter
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  unfold dcenter
  congr 1 <;> congr 1 <;> ring

theorem dil5_eq (k : ℤ) (ij : ℤ × ℤ) :
    closedBall (sqcenter k ij) (5 * (2:ℝ) ^ k / 2) =
      Set.Icc (((ij.1 : ℝ) - 2) * 2 ^ k) (((ij.1 : ℝ) + 3) * 2 ^ k) ×ˢ
        Set.Icc (((ij.2 : ℝ) - 2) * 2 ^ k) (((ij.2 : ℝ) + 3) * 2 ^ k) := by
  unfold sqcenter
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  unfold dcenter
  congr 1 <;> congr 1 <;> ring

theorem pow_shift (k : ℤ) (n : ℕ) : (2:ℝ) ^ (k + (n : ℤ)) = (2:ℝ) ^ n * (2:ℝ) ^ k := by
  rw [zpow_add₀ two_ne_zero, zpow_natCast]; ring

/-- Open dyadic intervals of levels `k` and `k+n` that meet: the small one is nested in the big one (integer form). -/
theorem meet1 (k : ℤ) (n : ℕ) (i i' : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo ((i : ℝ) * 2 ^ k) (((i : ℝ) + 1) * 2 ^ k))
    (hx' : x ∈ Set.Ioo ((i' : ℝ) * 2 ^ (k + (n : ℤ))) (((i' : ℝ) + 1) * 2 ^ (k + (n : ℤ)))) :
    i' * 2 ^ n ≤ i ∧ i + 1 ≤ (i' + 1) * 2 ^ n := by
  have hp : 0 < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  rw [pow_shift] at hx'
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hx'1, hx'2⟩ := hx'
  have a1 : (i' : ℝ) * 2 ^ n * 2 ^ k < ((i : ℝ) + 1) * 2 ^ k := by linarith
  have a2 : (i : ℝ) * 2 ^ k < ((i' : ℝ) + 1) * 2 ^ n * 2 ^ k := by linarith
  have b1 : (i' : ℝ) * 2 ^ n < (i : ℝ) + 1 := lt_of_mul_lt_mul_right a1 hp.le
  have b2 : (i : ℝ) < ((i' : ℝ) + 1) * 2 ^ n := lt_of_mul_lt_mul_right a2 hp.le
  have c1 : i' * 2 ^ n < i + 1 := by exact_mod_cast b1
  have c2 : i < (i' + 1) * 2 ^ n := by exact_mod_cast b2
  exact ⟨Int.lt_add_one_iff.mp c1, Int.add_one_le_iff.mpr c2⟩

/-- Nested indices give nested 5-dilations (one coordinate). -/
theorem dil1_mono (k : ℤ) (n : ℕ) (i i' : ℤ) (h1 : i' * 2 ^ n ≤ i) (h2 : i + 1 ≤ (i' + 1) * 2 ^ n) :
    Set.Icc (((i : ℝ) - 2) * 2 ^ k) (((i : ℝ) + 3) * 2 ^ k) ⊆
      Set.Icc (((i' : ℝ) - 2) * 2 ^ (k + (n : ℤ))) (((i' : ℝ) + 3) * 2 ^ (k + (n : ℤ))) := by
  have hp : 0 < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  have hm : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have r1 : (i' : ℝ) * 2 ^ n ≤ i := by exact_mod_cast h1
  have r2 : (i : ℝ) + 1 ≤ ((i' : ℝ) + 1) * 2 ^ n := by exact_mod_cast h2
  rw [pow_shift]
  apply Set.Icc_subset_Icc
  · have : ((i' : ℝ) - 2) * 2 ^ n ≤ (i : ℝ) - 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hp.le]
  · have : (i : ℝ) + 3 ≤ ((i' : ℝ) + 3) * 2 ^ n := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hp.le]

theorem parent_nest (n' : ℕ) (i i' : ℤ) (h1 : i' * 2 ^ (n' + 1) ≤ i) (h2 : i + 1 ≤ (i' + 1) * 2 ^ (n' + 1)) :
    i' * 2 ^ n' ≤ i / 2 ∧ i / 2 + 1 ≤ (i' + 1) * 2 ^ n' := by
  have hb : (1:ℤ) ≤ 2 ^ n' := one_le_pow₀ (by norm_num)
  have e1 : i' * 2 ^ (n' + 1) = 2 * (i' * 2 ^ n') := by ring
  have e2 : (i' + 1) * 2 ^ (n' + 1) = 2 * (i' * 2 ^ n') + 2 * 2 ^ n' := by ring
  have e3 : (i' + 1) * 2 ^ n' = i' * 2 ^ n' + 2 ^ n' := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  generalize i' * 2 ^ n' = a at h1 h2 ⊢
  generalize (2:ℤ) ^ n' = b at hb h2 ⊢
  omega

/-- "Their interiors are disjoint by the nesting property of dyadic squares": two different maximal admissible
dyadic squares have disjoint interiors. -/
theorem maximal_interiors_disjoint {U : Set (ℝ × ℝ)} {k k' : ℤ} {ij ij' : ℤ × ℤ}
    (h : Maximal U k ij) (h' : Maximal U k' ij') (hne : (k, ij) ≠ (k', ij')) :
    Disjoint (ball (sqcenter k ij) ((2:ℝ) ^ k / 2)) (ball (sqcenter k' ij') ((2:ℝ) ^ k' / 2)) := by
  wlog hkk : k ≤ k' generalizing k k' ij ij'
  · exact (this h' h (Ne.symm hne) (not_le.1 hkk).le).symm
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hkk)
  have hk' : k' = k + (n : ℤ) := by omega
  subst hk'
  refine Set.disjoint_left.2 (fun x hx hx' => ?_)
  rw [dball_eq, Set.mem_prod] at hx hx'
  obtain ⟨a1, a2⟩ := meet1 k n ij.1 ij'.1 hx.1 hx'.1
  obtain ⟨b1, b2⟩ := meet1 k n ij.2 ij'.2 hx.2 hx'.2
  cases n with
  | zero =>
    apply hne
    simp only [pow_zero, mul_one] at a1 a2 b1 b2
    have e1 : ij.1 = ij'.1 := by omega
    have e2 : ij.2 = ij'.2 := by omega
    simp [Prod.ext_iff, e1, e2]
  | succ n' =>
    apply h.2
    have e : k + ((n' + 1 : ℕ) : ℤ) = (k + 1) + (n' : ℤ) := by push_cast; ring
    have hbig := h'.1
    unfold Admissible at hbig ⊢
    rw [e] at hbig
    refine subset_trans ?_ hbig
    simp only [parentIdx]
    rw [dil5_eq, dil5_eq]
    apply Set.prod_mono
    · exact dil1_mono (k + 1) n' (ij.1 / 2) ij'.1 (parent_nest n' _ _ a1 a2).1 (parent_nest n' _ _ a1 a2).2
    · exact dil1_mono (k + 1) n' (ij.2 / 2) ij'.2 (parent_nest n' _ _ b1 b2).1 (parent_nest n' _ _ b1 b2).2

/-- For a maximal square, `5l/2 <= d(p,U^c) <= 11l/2` with `l = 2^k`. -/
theorem maximal_center_bounds {U : Set (ℝ × ℝ)} (hU : (Uᶜ).Nonempty) {k : ℤ} {ij : ℤ × ℤ}
    (h : Maximal U k ij) :
    5 * (2:ℝ) ^ k / 2 ≤ infDist (sqcenter k ij) Uᶜ ∧ infDist (sqcenter k ij) Uᶜ ≤ 11 * (2:ℝ) ^ k / 2 := by
  have e : 5 * (2:ℝ) ^ (k + 1) / 2 = 5 * (2:ℝ) ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring
  have hpar := h.2
  unfold Admissible at hpar
  rw [e] at hpar
  exact center_infDist_bounds hU h.1 hpar (le_of_eq (parent_dist k ij))

/-- The paper's bound D for the maximal admissible dyadic squares of `U`: at most 125 of their 1.2-enlargements
meet the 1.2-enlargement of a given one (itself included). Only maximality is assumed; disjointness is proved. -/
theorem neighbour_count_maximal {U : Set (ℝ × ℝ)} (hU : (Uᶜ).Nonempty) (S : Finset (ℤ × (ℤ × ℤ)))
    (hS : ∀ q ∈ S, Maximal U q.1 q.2) (k0 : ℤ) (ij0 : ℤ × ℤ) (h0 : Maximal U k0 ij0)
    (hmeet : ∀ q ∈ S, (closedBall (sqcenter q.1 q.2) (3 / 5 * (2:ℝ) ^ q.1) ∩
      closedBall (sqcenter k0 ij0) (3 / 5 * (2:ℝ) ^ k0)).Nonempty) :
    S.card ≤ 125 :=
  neighbour_count_whitney S (fun q => sqcenter q.1 q.2) (fun q => q.1) (sqcenter k0 ij0) k0
    (fun q hq => maximal_center_bounds hU (hS q hq)) (maximal_center_bounds hU h0)
    (fun q hq q' hq' hne => maximal_interiors_disjoint (hS q hq) (hS q' hq') (by simpa using hne)) hmeet

/-! ### Existence and cover: every point of a bounded open `U` lies in a maximal admissible dyadic square
("Every point of U lies in an admissible small dyadic square, and maximal squares exist since U is bounded") -/

/-- Index of the level-`k` dyadic square containing `z` (floor index; closed squares cover). -/
noncomputable def idx (k : ℤ) (z : ℝ × ℝ) : ℤ × ℤ := (⌊z.1 / (2:ℝ) ^ k⌋, ⌊z.2 / (2:ℝ) ^ k⌋)

theorem floor_bounds (k : ℤ) (x : ℝ) :
    (⌊x / (2:ℝ) ^ k⌋ : ℝ) * 2 ^ k ≤ x ∧ x ≤ ((⌊x / (2:ℝ) ^ k⌋ : ℝ) + 1) * 2 ^ k := by
  have hp : 0 < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  have h1 := Int.floor_le (x / (2:ℝ) ^ k)
  have h2 := Int.lt_floor_add_one (x / (2:ℝ) ^ k)
  constructor
  · rw [← le_div_iff₀ hp]; exact h1
  · rw [← div_le_iff₀ hp]; exact h2.le

theorem mem_dsquare_idx (k : ℤ) (z : ℝ × ℝ) : z ∈ closedBall (sqcenter k (idx k z)) ((2:ℝ) ^ k / 2) := by
  rw [dsquare_eq, Set.mem_prod]
  exact ⟨floor_bounds k z.1, floor_bounds k z.2⟩

theorem floor_parent (k : ℤ) (x : ℝ) : ⌊x / (2:ℝ) ^ k⌋ / 2 = ⌊x / (2:ℝ) ^ (k + 1)⌋ := by
  have hk : (2:ℝ) ^ (k + 1) = 2 * (2:ℝ) ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring
  have hp : 0 < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  set y := x / (2:ℝ) ^ k with hy
  have hxy : x / (2:ℝ) ^ (k + 1) = y / 2 := by rw [hk, hy]; field_simp
  rw [hxy, eq_comm, Int.floor_eq_iff]
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  have q1 : 2 * (⌊y⌋ / 2) ≤ ⌊y⌋ := by omega
  have q2 : ⌊y⌋ ≤ 2 * (⌊y⌋ / 2) + 1 := by omega
  have r1 : 2 * ((⌊y⌋ / 2 : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast q1
  have r2 : (⌊y⌋ : ℝ) ≤ 2 * ((⌊y⌋ / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast q2
  constructor <;> linarith

theorem parentIdx_idx (k : ℤ) (z : ℝ × ℝ) : parentIdx (idx k z) = idx (k + 1) z := by
  simp only [parentIdx, idx, floor_parent]

/-- Every point of a bounded open set lies in a maximal admissible dyadic square (its level-`k` floor square). -/
theorem exists_maximal {U : Set (ℝ × ℝ)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {z : ℝ × ℝ}
    (hz : z ∈ U) : ∃ k : ℤ, Maximal U k (idx k z) ∧ z ∈ closedBall (sqcenter k (idx k z)) ((2:ℝ) ^ k / 2) := by
  classical
  -- small squares are admissible
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo z hz
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε / 3 by linarith) (show (1:ℝ) / 2 < 1 by norm_num)
  have hinh : ∃ k : ℤ, Admissible U k (idx k z) := by
    refine ⟨-(n : ℤ), ?_⟩
    have e : (2:ℝ) ^ (-(n : ℤ)) = (1 / 2) ^ n := by rw [zpow_neg, zpow_natCast, one_div_pow, one_div]
    intro y hy
    apply hball
    rw [mem_ball]
    have hzc := mem_closedBall.1 (mem_dsquare_idx (-(n : ℤ)) z)
    have hyc := mem_closedBall.1 hy
    have ht := dist_triangle y (sqcenter (-(n : ℤ)) (idx (-(n : ℤ)) z)) z
    rw [dist_comm] at hzc
    rw [e] at hzc hyc
    linarith
  -- bounded U: admissible levels are bounded above
  obtain ⟨R, hR⟩ := hUb.subset_closedBall z
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (show (1:ℝ) < 2 by norm_num)
  have hbdd : ∃ b : ℤ, ∀ k : ℤ, Admissible U k (idx k z) → k ≤ b := by
    refine ⟨m, fun k hk => ?_⟩
    set c := sqcenter k (idx k z)
    have hp : 0 < (2:ℝ) ^ k := zpow_pos (by norm_num) k
    set y : ℝ × ℝ := (c.1 + 5 * (2:ℝ) ^ k / 2, c.2) with hydef
    have hyc : dist y c = 5 * (2:ℝ) ^ k / 2 := by
      rw [hydef, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (by positivity)]
      exact max_eq_left (by positivity)
    have hyU : y ∈ U := hk (mem_closedBall.2 hyc.le)
    have hyz := mem_closedBall.1 (hR hyU)
    have hzc := mem_closedBall.1 (mem_dsquare_idx k z)
    have ht := dist_triangle y z c
    have h2R : (2:ℝ) ^ k ≤ R := by linarith
    have hlt : (2:ℝ) ^ k < (2:ℝ) ^ (m : ℤ) := by rw [zpow_natCast]; linarith
    exact ((zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 hlt).le
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  refine ⟨k, ⟨hk, fun hpar => ?_⟩, mem_dsquare_idx k z⟩
  rw [parentIdx_idx] at hpar
  have := hmax (k + 1) hpar
  omega

/-- "These squares cover U": every point of `U` lies in the closed square of a maximal admissible dyadic square. -/
theorem maximal_cover {U : Set (ℝ × ℝ)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    U ⊆ ⋃ (k : ℤ) (ij : ℤ × ℤ) (_ : Maximal U k ij), closedBall (sqcenter k ij) ((2:ℝ) ^ k / 2) := by
  intro z hz
  obtain ⟨k, hk, hzk⟩ := exists_maximal hUo hUb hz
  exact Set.mem_iUnion₂.2 ⟨k, idx k z, Set.mem_iUnion.2 ⟨hk, hzk⟩⟩

/-! ### Tiles near the curve -/

/-- "cr/2 <= d(z,U^c) <= 6l, giving the last assertion" with c' = c/12: `w` is the curve point nearest `z`. -/
theorem tile_side_near_curve {U : Set (ℝ × ℝ)} {p z w : ℝ × ℝ} {l c r : ℝ}
    (hw : c * r ≤ infDist w Uᶜ) (hzw : dist z w ≤ c * r / 2) (hz : dist z p ≤ l / 2)
    (hp : infDist p Uᶜ ≤ 11 * l / 2) : c * r / 12 ≤ l := by
  have h1 : infDist w Uᶜ ≤ infDist z Uᶜ + dist w z := infDist_le_infDist_add_dist
  have h2 : infDist z Uᶜ ≤ infDist p Uᶜ + dist z p := infDist_le_infDist_add_dist
  rw [dist_comm] at h1
  linarith

/-- The same with general margins: `A <= d(w,U^c)`, `d(z,w) <= B` give `(A - B)/6 <= l`. With a Euclidean
hypothesis, `A = cr/sqrt 2` and `B = cr/2` (max norm <= Euclidean). -/
theorem tile_side_general {U : Set (ℝ × ℝ)} {p z w : ℝ × ℝ} {l A B : ℝ}
    (hw : A ≤ infDist w Uᶜ) (hzw : dist z w ≤ B) (hz : dist z p ≤ l / 2)
    (hp : infDist p Uᶜ ≤ 11 * l / 2) : (A - B) / 6 ≤ l := by
  have h1 : infDist w Uᶜ ≤ infDist z Uᶜ + dist w z := infDist_le_infDist_add_dist
  have h2 : infDist z Uᶜ ≤ infDist p Uᶜ + dist z p := infDist_le_infDist_add_dist
  rw [dist_comm] at h1
  linarith


/-! ### The lemma as stated: only `IsOpen U` and `Bornology.IsBounded U` -/

/-- A bounded set in the plane has nonempty complement. -/
theorem compl_nonempty_of_bounded {U : Set (ℝ × ℝ)} (hUb : Bornology.IsBounded U) : (Uᶜ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  subst h
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : ℝ × ℝ)
  have hm := mem_closedBall.1 (hR (Set.mem_univ ((|R| + 1 : ℝ), (0:ℝ))))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hm
  have h1 : |(|R| + 1 : ℝ) - 0| ≤ R := le_trans (le_max_left _ _) hm
  rw [sub_zero, abs_of_pos (by positivity)] at h1
  linarith [le_abs_self R]

/-- `lem:bufferedtiles` (v9 l.582, v11 the same). For a bounded open `U` in the plane (maximum norm), the maximal
dyadic squares `C` with closure(5C) in `U`: (1) cover `U` by their closures; (2) have pairwise disjoint interiors;
(3) at most `D = 125` of their 1.2-enlargements meet any given one, itself included; (4) if `w` is at distance at
least `c r` from `Uᶜ` (any point of the curve) and `z` lies in the tile within `c r / 2` of `w`, then the tile's
side `2^k` is at least `c' r` with `c' = c / 12`. -/
theorem buffered_tiles {U : Set (ℝ × ℝ)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    (U ⊆ ⋃ (k : ℤ) (ij : ℤ × ℤ) (_ : Maximal U k ij), closedBall (sqcenter k ij) ((2:ℝ) ^ k / 2)) ∧
    (∀ (k k' : ℤ) (ij ij' : ℤ × ℤ), Maximal U k ij → Maximal U k' ij' → (k, ij) ≠ (k', ij') →
      Disjoint (ball (sqcenter k ij) ((2:ℝ) ^ k / 2)) (ball (sqcenter k' ij') ((2:ℝ) ^ k' / 2))) ∧
    (∀ (S : Finset (ℤ × (ℤ × ℤ))) (k0 : ℤ) (ij0 : ℤ × ℤ), (∀ q ∈ S, Maximal U q.1 q.2) →
      Maximal U k0 ij0 →
      (∀ q ∈ S, (closedBall (sqcenter q.1 q.2) (3 / 5 * (2:ℝ) ^ q.1) ∩
        closedBall (sqcenter k0 ij0) (3 / 5 * (2:ℝ) ^ k0)).Nonempty) → S.card ≤ 125) ∧
    (∀ (k : ℤ) (ij : ℤ × ℤ) (z w : ℝ × ℝ) (c r : ℝ), Maximal U k ij →
      z ∈ closedBall (sqcenter k ij) ((2:ℝ) ^ k / 2) → c * r ≤ infDist w Uᶜ → dist z w ≤ c * r / 2 →
      c * r / 12 ≤ (2:ℝ) ^ k) := by
  have hU := compl_nonempty_of_bounded hUb
  refine ⟨maximal_cover hUo hUb, fun k k' ij ij' h h' hne => maximal_interiors_disjoint h h' hne,
    fun S k0 ij0 hS h0 hmeet => neighbour_count_maximal hU S hS k0 ij0 h0 hmeet, ?_⟩
  intro k ij z w c r h hz hw hzw
  exact tile_side_near_curve hw hzw (mem_closedBall.1 hz) (maximal_center_bounds hU h).2

end FedV8BufferedTiles48
