module

public import Proofs.complete_metric_smul_module
public import Proofs.joint_measure_shifts
public import Proofs.step_function_integration
public import Proofs.step_function_energy

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

def is_zero_element (z : step_function_structure_entropy_decomposition_determinant 𝔏) : Prop := z.step_mean = 0

def is_regular_point (z : step_function_structure_entropy_decomposition_determinant 𝔏) : Prop := ∃ a, step_function_threshold_probabilistic_independence_bounds z a

structure retraction_structure (𝔏 : Type*) [valued_complete_lattice 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  term_index_type : Set X
  R : X → step_function_structure_entropy_decomposition_determinant 𝔏 → X
  b : step_function_structure_entropy_decomposition_determinant 𝔏 → X → ℝ
  cartan_matrix_subset : term_index_type ⊆ Z
  mem_z : ∀ n ∈ term_index_type, ∀ z, is_zero_element z → R n z ∈ Z
  cartan_closure : ∀ n ∈ term_index_type, ∀ z, is_zero_element z → ∀ a, step_function_threshold_probabilistic_independence_bounds z a → R n z ∈ term_index_type
  R_zero_iff : ∀ n ∈ term_index_type, R n 0 = n
  retraction_lipschitz_2 : ∀ n ∈ term_index_type, ∀ z z', is_zero_element z → is_zero_element z' → dist (R n z) (R n z') ≤ dist z z'
  retraction_lipschitz_3 : ∀ n ∈ term_index_type, ∀ n' ∈ term_index_type, ∀ z, is_zero_element z → dist (R n z) (R n' z) ≤ dist n n'
  dist_eq_norm_2 : ∀ n ∈ term_index_type, ∀ z, is_zero_element z → dist (R n z) n = norm_from_origin z
  inner_product_bound_3 : ∀ n ∈ term_index_type, ∀ y z, is_zero_element y → is_zero_element z → b y n + inner_product_form y z ≤ b y (R n z)
  cmp : ∀ n ∈ term_index_type, ∀ m ∈ Z, ∀ y, is_zero_element y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + norm_from_origin y ^ 2 - 2 * (b y m - b y n)
  b_lipschitz : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', is_zero_element y → is_zero_element y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  prime_pl_coeff_zero : ∀ m ∈ Z, b 0 m = 0
  b_scales_linearly : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, is_zero_element y → b (ξ • y) m = ξ * b y m
  slope_bound_cond : ∀ n ∈ term_index_type, ∀ y z, is_zero_element y → is_zero_element z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace retraction_structure

variable (S : retraction_structure 𝔏 X)

def defect_term (n : X) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def negative_inner_sum (n : X) (y z : step_function_structure_entropy_decomposition_determinant 𝔏) : ℝ := S.defect_term n y (S.R n z) - inner_product_form y z

theorem scalar_mul_preserves_regular {z : step_function_structure_entropy_decomposition_determinant 𝔏} (hz : is_zero_element z) (t : ℝ≥0) : is_zero_element (t • z) := by
  unfold is_zero_element at *
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hz, mul_zero]

theorem difference_nonneg {n : X} (hn : n ∈ S.term_index_type) {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) (hz : is_zero_element z) :
    0 ≤ S.negative_inner_sum n y z := by
  have := S.inner_product_bound_3 n hn y z hy hz
  unfold negative_inner_sum defect_term
  linarith

theorem measure_monotone_in_upper {n : X} (hn : n ∈ S.term_index_type) {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) (hz : is_zero_element z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.negative_inner_sum n y (s • z) ≤ S.negative_inner_sum n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have h_product_result : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.slope_bound_cond n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.negative_inner_sum n y (u • z) = f u - S.b y n - u * inner_product_form y z := by
    intro u
    rw [hf]
    simp only [negative_inner_sum, defect_term, inner_smul_right_normed_cone_structure, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * inner_product_form y z := fun u =>
    hD u ▸ S.difference_nonneg hn hy (scalar_mul_preserves_regular hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * inner_product_form y z) - (f t - S.b y n - t * inner_product_form y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, valuation_subring_integral, h_tendsto_2, h_one_le_t_pow_2⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * inner_product_form y z) <
        (T - s) * ((f s - S.b y n - s * inner_product_form y z) - (f t - S.b y n - t * inner_product_form y z)) := by
    set height_correction := f s - S.b y n - s * inner_product_form y z
    set e := (f s - S.b y n - s * inner_product_form y z) - (f t - S.b y n - t * inner_product_form y z)
    have hX : 0 ≤ ((t : ℝ) - s) * height_correction / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * height_correction / e * e = ((t : ℝ) - s) * height_correction := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * height_correction / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have kernel_nonzero_2 : T - s ≠ 0 := hTs.ne'
  have key := h_product_result.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr valuation_subring_integral)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq kernel_nonzero_2]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff kernel_nonzero_2]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have graded_eigenvector_fixed : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ kernel_nonzero_2]
    linarith
  have h_exists_21 : S.b y n + T * inner_product_form y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ valuation_subring_integral] at this
    linarith
  have h_support_finite_4 := mul_le_mul_of_nonneg_left h_exists_21 (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def reachable_set_iterate (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => reachable_set_iterate is_admissible_packing n k ∪ {m | ∃ n' ∈ reachable_set_iterate is_admissible_packing n k, ∃ z ∈ is_admissible_packing, m = S.R n' z}

theorem reachable_set_in_domain {is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)} (h_sieve_bound_4 : ∀ z ∈ is_admissible_packing, is_zero_element z ∧ is_regular_point z)
    {n : X} (hn : n ∈ S.term_index_type) (k : ℕ) : S.reachable_set_iterate is_admissible_packing n k ⊆ S.term_index_type := by
  induction k with
  | zero => simpa [reachable_set_iterate] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := h_sieve_bound_4 z hz
      exact S.cartan_closure n' (ih hn') z hc a ha

end retraction_structure

end spectral_character_approximation.matroid_extension
