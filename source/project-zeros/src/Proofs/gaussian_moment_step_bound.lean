module

public import Proofs.step_function_degree_bounds
public import Proofs.entropy_gaussian_bounds
public import Proofs.submodule_coloring_predicate
public import Proofs.gaussian_moment_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

theorem fourth_moment_standard_gaussian_equals_three_bilinear_height_log_bound : fourth_moment_standard_gaussian = 3 := by
  unfold fourth_moment_standard_gaussian
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [gaussian_even_moment]
  norm_num [Nat.doubleFactorial]

theorem pi_times_coefficient_le_2000 : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ 2000 := by
  rw [fourth_moment_standard_gaussian_equals_three_bilinear_height_log_bound]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem deg_top_subunit_zero : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.degree_top_is_zero (geometric_data.triv A) (ι := Unit); rwa [d.trivial_degree_equals_deg] at this

theorem deg_bot_subunit_zero : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.degree_bot_is_zero (geometric_data.triv A) (ι := Unit); rwa [d.trivial_degree_equals_deg] at this

theorem step_of_shifted_truncated_function (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.quantize_step δ θ h).is_rat_trunc a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem ceiling_rounding_error_le_delta {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem shifted_truncated_is_valid {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.finite_step_range_condition (((A.F x).quantize_step δ θ h).is_rat_trunc a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [step_of_shifted_truncated_function]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [step_of_shifted_truncated_function]
    split_ifs
    · exact base_case_is_good (top_in A)
    · exact base_case_is_good ⟨x, _, hx, rfl⟩
    · exact base_case_is_good (bot_in A)

theorem degree_of_step_bounded {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).quantize_step δ θ h).is_rat_trunc a).step b) ≤
      (3 + 4 * √fourth_moment_standard_gaussian) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √fourth_moment_standard_gaussian) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [step_of_shifted_truncated_function]
  split_ifs
  · rw [deg_top_subunit_zero]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toadmissible_structure_entropy_decomposition_determinant.step_norm_identity hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).2]; exact dist_nonneg
    have := bin_entropy_rational_decay_bound hσ h (ceiling_rounding_error_le_delta θ b h)
    linarith
  · rw [deg_bot_subunit_zero]; linarith

theorem degree_bound_from_pi_estimate {C : ℝ} (hC : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ C) : d.bounded_approximation_property_height_and_prime_bounds C := by
  intro x δ θ h a hx
  have hfin := shifted_truncated_is_valid (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.degree_step_integrable_height_and_prime_bounds_3 hfin
  have hb := (lorentzian_integrable hs).const_mul (3 + 4 * √fourth_moment_standard_gaussian)
  have hK : 0 ≤ 3 + 4 * √fourth_moment_standard_gaussian := by positivity
  have key : d.D (((A.F x).quantize_step δ θ h).is_rat_trunc a) ≤ (3 + 4 * √fourth_moment_standard_gaussian) * ((x.norm + δ) * Real.pi) := by
    rw [entropy_structure.D, ← integral_neg, ← lorentzian_integral_equals_pi_s hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => degree_of_step_bounded d hx θ h a b
  rw [(A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).2]
  have : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end additive_combinatorics_sieve.entropy_admissibility
