module
public import Proofs.height_bound_definitions
public import Proofs.height_product_formula_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem theorem_of_transformed_A_height_and_lattice_definitions_2 {A : ℕ → ℕ → ℕ → ℕ} (hN : computable_bound_family A) (hU : height_bound_statement_height_and_lattice_definitions)
    (h1 : unit_product_height_bound_height_and_lattice_definitions) (hB : height_basic_inequalities) (h_log_norm_identity : some_nonnegativity_property) : subspace_theorem_bound_property (auxiliary_bound_A_height_and_lattice_definitions A) := by
  intro n d K _ _ hd T a x hx hsum norm_sq_le_bound
  obtain ⟨h_poly_coeff_nonneg, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, valuation_bound_submodule_2, _⟩ := h_log_norm_identity K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [height_bound_alpha] at hAD; linarith
  have moller_column_decomposition : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (auxiliary_bound_A_height_and_lattice_definitions A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [auxiliary_bound_A_height_and_lattice_definitions]; push_cast; ring
  rw [hcast]
  have h_nonneg_20 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have corollary_Q : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, norm_sq_le_bound, h_poly_coeff_nonneg, hAD, hcast, h_nonneg_20, corollary_Q, quadratic_form_real_part_nonnegativity with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, h_poly_coeff_nonneg, _, _, h_nonneg_20, corollary_Q, quadratic_form_real_part_nonnegativity =>
    have house_one_le_one_house_function_and_theta_polynomials := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T) := by positivity
    have h_deg : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right h_deg (by positivity : (0 : ℝ) ≤ 1 + height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T))
    nlinarith
  | m + 2, a, x, hx, hsum, norm_sq_le_bound, h_poly_coeff_nonneg, _, _, h_nonneg_20, corollary_Q, quadratic_form_real_part_nonnegativity =>
    obtain ⟨h_witness_27, hN1, valuation_ring_hom_prop_2⟩ := hU K (m + 2) T a x hx hsum norm_sq_le_bound
    have hs : ∑ i, cons_neg_one_mul a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [cons_neg_one_mul, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (cons_neg_one_mul a x) hs h_witness_27
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have n_ge_one : Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (product_abs_norms_finite_places T) := div_le_self valuation_bound_submodule_2 moller_column_decomposition
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have omega1_relation : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : normalized_place_height (cons_neg_one_mul a x) ≤ Real.log (product_abs_norms_finite_places T) + 2 * ((m + 2 : ℕ) : ℝ) * height_with_unity_prepended a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h_witness_56 : Real.log (product_abs_norms_finite_places T) + 2 * ((m + 2 : ℕ) : ℝ) * height_with_unity_prepended a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T)) := by
      nlinarith [mul_nonneg omega1_relation hD0, mul_nonneg omega1_relation valuation_bound_submodule_2]
    have choice_I2_lower_bound := mul_le_mul_of_nonneg_left h_witness_56 hc0
    have choice_alpha_exponential_bound : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T)) :=
      mul_le_mul_of_nonneg_left (by linarith) h_nonneg_20
    have choice_lower_bound : ((m + 2 : ℕ) : ℝ) * height_with_unity_prepended a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T)) :=
      mul_le_mul_of_nonneg_left (by linarith) omega1_relation
    have hS0 : 0 ≤ 1 + height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T) := by linarith
    linarith

theorem theorem_of_transformed_A_height_and_lattice_definitions_3 {A : ℕ → ℕ → ℕ → ℕ} (hN : computable_bound_family A) (morphism_evaluation_at_points : integer_coprime_height_bound)
    (h2 : degenerate_case_statement) : sum_zero_bound_property (auxiliary_bound_B_height_and_lattice_definitions A) := by
  intro n a hsum hgcd norm_sq_le_bound i
  have h_radical_ge_one : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (radical_height_and_lattice_definitions m : ℝ) → (1 : ℝ) ≤ (2 * (radical_height_and_lattice_definitions m : ℝ)) ^ auxiliary_bound_B_height_and_lattice_definitions A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, norm_sq_le_bound, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, norm_sq_le_bound, i =>
    have kernel_nonzero : ∀ j, a j ≠ 0 := by
      intro j hj
      have := norm_sq_le_bound {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := morphism_evaluation_at_points 1 a hgcd kernel_nonzero
    have height_zero_one_bound : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a height_zero_one_bound hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact h_radical_ge_one _ (by linarith)
  | m + 2, a, hsum, hgcd, norm_sq_le_bound, i =>
    have kernel_nonzero : ∀ j, a j ≠ 0 := by
      intro j hj
      have := norm_sq_le_bound {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := morphism_evaluation_at_points (m + 2) a hgcd kernel_nonzero
    have h_sum_zero : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have h_no_proper_subsum : no_proper_subsum_zero (fun j => (a j : ℚ)) := by
      intro I hI smul_is_unit_submodule h
      apply norm_sq_le_bound I hI smul_is_unit_submodule
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_sum_zero h_no_proper_subsum
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (kernel_nonzero i)
    have h_log_two_nonneg : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have radical_height_pos : (0 : ℝ) < radical_height_and_lattice_definitions (∏ j, (a j).natAbs) := by linarith
    have log_nonneg_8 : 0 ≤ Real.log (radical_height_and_lattice_definitions (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have log_abs_le_log_sup : Real.log |(a i : ℝ)| ≤ Real.log (sup_norm_integer_vector a) := Real.log_le_log (by linarith) (hle i)
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((auxiliary_bound_B_height_and_lattice_definitions A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [auxiliary_bound_B_height_and_lattice_definitions]; push_cast; ring
    rw [hcast]
    have corollary_Q : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at corollary_Q ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg h_poly_coeff_nonneg log_nonneg_8, mul_nonneg corollary_Q log_nonneg_8, mul_le_mul_of_nonneg_left h_log_two_nonneg h_poly_coeff_nonneg]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
