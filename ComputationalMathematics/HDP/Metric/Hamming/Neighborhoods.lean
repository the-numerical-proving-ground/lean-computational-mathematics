import ComputationalMathematics.HDP.Metric.Hamming.Basic

/-!
# Witnessed neighborhoods in the normalized Hamming cube

Singleton neighborhoods agree with the explicit normalized-distance sublevel.
A radius below one coordinate step gives a singleton, so positive and
nonnegative radii give the same family in positive dimension.
Normalized radius t corresponds exactly to raw radius n*t, and every radius
at least one covers the entire cube.
-/

noncomputable section
namespace NumStability.HDP.Metric.Hamming
open NumStability.HDP.Coding

/-- A literal normalized-distance neighborhood with an actual set witness. -/
def closedNeighborhood {n : ℕ} (A : Set (BinaryWord n)) (r : ℝ) : Set (BinaryWord n) :=
  {x | ∃ y ∈ A, normalizedDistance x y ≤ r}

/-- The normalized-distance closed ball around a binary word. -/
def closedBall {n : ℕ} (x : BinaryWord n) (r : ℝ) : Set (BinaryWord n) :=
  {y | normalizedDistance x y ≤ r}

/-- The distance expression is symmetric. -/
theorem normalizedDistance_comm {n : ℕ} (x y : BinaryWord n) :
    normalizedDistance x y = normalizedDistance y x := by
  unfold normalizedDistance
  rw [hammingDist_comm]

/-- A singleton witnessed neighborhood is the corresponding closed ball. -/
@[simp] theorem closedNeighborhood_singleton {n : ℕ} (x : BinaryWord n) (r : ℝ) :
    closedNeighborhood ({x} : Set (BinaryWord n)) r = closedBall x r := by
  ext y
  simp [closedNeighborhood, closedBall, normalizedDistance_comm]

/-- Every nonzero distance has at least one coordinate step. -/
theorem normalizedDistance_one_div_le {n : ℕ} (hn : 0 < n)
    {x y : BinaryWord n} (hxy : x ≠ y) :
    1 / (n : ℝ) ≤ normalizedDistance x y := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcount : 1 ≤ hammingDist x y :=
    Nat.one_le_iff_ne_zero.mpr (fun h => hxy (eq_of_hammingDist_eq_zero h))
  unfold normalizedDistance
  exact (div_le_div_iff_of_pos_right hnR).2 (by exact_mod_cast hcount)

/-- A nonnegative radius smaller than one coordinate step gives a singleton. -/
theorem closedBall_eq_singleton_of_lt_one_div {n : ℕ} (hn : 0 < n)
    (x : BinaryWord n) {r : ℝ} (hr : 0 ≤ r) (ht : r < 1 / (n : ℝ)) :
    closedBall x r = {x} := by
  ext y
  constructor
  · intro hy
    have hxy : x = y := by
      by_contra hne
      exact (not_lt_of_ge (normalizedDistance_one_div_le hn hne))
        ((show normalizedDistance x y ≤ r from hy).trans_lt ht)
    simp [hxy]
  · intro hy
    have : y = x := Set.mem_singleton_iff.mp hy
    subst y
    simpa [closedBall, normalizedDistance] using hr

/-- Radius zero is exactly the singleton in positive dimension. -/
@[simp] theorem closedBall_zero {n : ℕ} (hn : 0 < n) (x : BinaryWord n) :
    closedBall x 0 = {x} := by
  apply closedBall_eq_singleton_of_lt_one_div hn x le_rfl
  positivity

/-- A zero-radius ball also has a strictly positive radius. -/
theorem exists_positive_radius_for_zero {n : ℕ} (hn : 0 < n) (x : BinaryWord n) :
    ∃ r : ℝ, 0 < r ∧ closedBall x 0 = closedBall x r := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨1 / (2 * (n : ℝ)), by positivity, ?_⟩
  rw [closedBall_zero hn, closedBall_eq_singleton_of_lt_one_div hn x (by positivity)]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Positive and nonnegative radii define exactly the same family of balls. -/
theorem exists_positive_ball_iff_nonnegative {n : ℕ} (hn : 0 < n)
    (A : Set (BinaryWord n)) :
    (∃ x r, 0 < r ∧ A = closedBall x r) ↔
      (∃ x r, 0 ≤ r ∧ A = closedBall x r) := by
  constructor
  · rintro ⟨x, r, hr, hA⟩
    exact ⟨x, r, hr.le, hA⟩
  · rintro ⟨x, r, hr, hA⟩
    rcases eq_or_lt_of_le hr with hzero | hpos
    · have hzero' : r = 0 := hzero.symm
      subst r
      obtain ⟨s, hs, heq⟩ := exists_positive_radius_for_zero hn x
      exact ⟨x, s, hs, hA.trans heq⟩
    · exact ⟨x, r, hpos, hA⟩

/-- Raw disagreement-count sublevels use real radii. -/
def rawClosedBall {n : ℕ} (x : BinaryWord n) (s : ℝ) : Set (BinaryWord n) :=
  {y | (hammingDist x y : ℝ) ≤ s}

/-- Normalized radius t is raw-count radius n*t. -/
theorem normalizedDistance_le_iff_raw {n : ℕ} (hn : 0 < n)
    (x y : BinaryWord n) (t : ℝ) :
    normalizedDistance x y ≤ t ↔ (hammingDist x y : ℝ) ≤ (n : ℝ) * t := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold normalizedDistance
  rw [div_le_iff₀ hnR, mul_comm t]

/-- The exact ball rescaling retains every real radius and closed boundary. -/
theorem closedBall_eq_rawClosedBall {n : ℕ} (hn : 0 < n)
    (x : BinaryWord n) (t : ℝ) :
    closedBall x t = rawClosedBall x ((n : ℝ) * t) := by
  ext y
  exact normalizedDistance_le_iff_raw hn x y t

/-- Rescaling positive radii gives exactly the same set family. -/
theorem exists_positive_ball_iff_raw {n : ℕ} (hn : 0 < n)
    (A : Set (BinaryWord n)) :
    (∃ x t, 0 < t ∧ A = closedBall x t) ↔
      (∃ x s, 0 < s ∧ A = rawClosedBall x s) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨x, t, ht, hA⟩
    exact ⟨x, (n : ℝ) * t, mul_pos hnR ht,
      hA.trans (closedBall_eq_rawClosedBall hn x t)⟩
  · rintro ⟨x, s, hs, hA⟩
    refine ⟨x, s / (n : ℝ), div_pos hs hnR, ?_⟩
    rw [closedBall_eq_rawClosedBall hn]
    have heq : (n : ℝ) * (s / (n : ℝ)) = s := by field_simp [hnR.ne']
    rw [heq]
    exact hA

/-- The normalized distance has diameter at most one. -/
theorem normalizedDistance_le_one {n : ℕ} (hn : 0 < n) (x y : BinaryWord n) :
    normalizedDistance x y ≤ 1 := by
  rw [normalizedDistance_le_iff_raw hn]
  have h : hammingDist x y ≤ n := by
    simpa only [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
  simpa only [mul_one] using (show (hammingDist x y : ℝ) ≤ (n : ℝ) by exact_mod_cast h)

/-- Every radius at least one covers the whole cube. -/
theorem closedBall_eq_univ_of_one_le {n : ℕ} (hn : 0 < n) (x : BinaryWord n)
    {t : ℝ} (ht : 1 ≤ t) : closedBall x t = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  exact (normalizedDistance_le_one hn x y).trans ht

end NumStability.HDP.Metric.Hamming
