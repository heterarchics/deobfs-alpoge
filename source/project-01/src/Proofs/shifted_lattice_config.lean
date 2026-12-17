module
public import Proofs.theta_transform_degree
public import Proofs.rational_adjoin_wronskian

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem member_of_set (M : ℕ) : root_of_unity_exponential M ∈ adjoined_subfield M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def shifted_coordinate (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def pair_product_shifted (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (p : upper_triangle_indices g) : ℤ :=
  shifted_coordinate M c n p.1.1 * shifted_coordinate M c n p.1.2

private def weighted_sum_exponential (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    root_of_unity_exponential M ^ (8 * ∑ j, shifted_coordinate M c n j * ((c.2 j : ℕ) : ℤ))

private theorem eval_as_complex_linear {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    (shifted_coordinate M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [shifted_coordinate]
  push_cast
  field_simp

private theorem shifted_config_in_lattice {M : ℕ} (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    weighted_sum_exponential s M c n ∈ adjoined_subfield M := by
  refine mul_mem ?_ (zpow_mem (member_of_set M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [gauss_sum_cons]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem transformed_config_satisfies_property (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    subadditivity_condition_gaussian_theta_transformations (pair_product_shifted M c n) := by
  intro p
  simp only [pair_product_shifted, diagonal_index_gaussian_theta_transformations, abs_mul]
  have h := two_mul_le_add_sq |shifted_coordinate M c n p.1.1| |shifted_coordinate M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem bounded_transformed_configs_finite {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (B : ℕ) :
    {n : Fin g → ℤ | diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) ≤ B := hn
  simp only [diagonal_sum_gaussian_theta_transformations_3, pair_product_shifted, diagonal_index_gaussian_theta_transformations] at hn
  have hj : ∀ j, shifted_coordinate M c n j * shifted_coordinate M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => shifted_coordinate M c n i * shifted_coordinate M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (shifted_coordinate M c n j)
    have h2 := Int.le_self_sq (-shifted_coordinate M c n j)
    simp only [shifted_coordinate] at h h1 h2
    rcases le_or_gt 0 (n j) with quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity
    · nlinarith [mul_le_mul_of_nonneg_right hM1 quadratic_form_real_part_nonnegativity]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 quadratic_form_real_part_nonnegativity.le]

private theorem shifted_config_product_identity {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) (x : extended_domain_as_option g → ℂ) :
    weighted_sum_exponential s M c n * theta_exponential_factor M 0 (pair_product_shifted M c n) x =
      multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        theta_function_kernel (matrix_from_extended_function x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := eval_as_complex_linear hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (pair_product_shifted M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pair_product_shifted, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, shifted_coordinate M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [weighted_sum_exponential, theta_exponential_factor, theta_function_kernel, matrix_from_extended_function, quadratic_form_symmetric_matrix, pow_zero, one_mul,
    Complex.exp_add, root_of_unity_exponential, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem config_satisfies_diophantine_approx {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) :
    admissible_series_representability (adjoined_subfield M) M (matrix_function_in_ring s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, pair_product_shifted M c, weighted_sum_exponential s M c, shifted_config_in_lattice s c,
    transformed_config_satisfies_property M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact bounded_transformed_configs_finite hM c B
  · have hs := summable_product_norm_unit_shift s (τ := matrix_from_extended_function x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [shifted_config_product_identity hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem member_of_family_satisfies_property {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ rational_adjoin_subalgebra g M) :
    admissible_series_representability (adjoined_subfield M) M F := by
  unfold rational_adjoin_subalgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact admissible_algebra_map M (member_of_set M)
    · exact admissible_zero_function _ M
    · exact config_satisfies_diophantine_approx hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (localized_ring_gaussian_theta_transformations g) r = algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (localized_ring_gaussian_theta_transformations g)) ((algebraMap ℂ (localized_ring_gaussian_theta_transformations g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact admissible_algebra_map M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end bounded_height_framework_2.gaussian_theta_transformations
