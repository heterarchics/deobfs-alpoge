module
public import Proofs.galois_field_data_construction
public import Proofs.rational_approximation_4

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem exists_rational_approximation_bound {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, h_theta_5⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, factorial_divisibility_preservation⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, block_sign_matrix⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← h_theta_5]
  have h_sigma_exists_2 : 0 < σ := by linarith
  have main_hypothesis_bundle_instance : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have l_pos : 0 ≤ L := h_theta_5 ▸ Real.log_nonneg main_hypothesis_bundle_instance
  have h_exp_eq_abs_norm : Real.exp L = σ / δ := h_theta_5 ▸ Real.exp_log (by positivity)
  have from_membership : 1 ≤ k := by omega
  have algebra_map_mem_2 : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [factorial_divisibility_preservation]; push_cast; linarith
  have k_in_u : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [factorial_divisibility_preservation]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast from_membership
  have ha0 : 0 < a := by rw [block_sign_matrix]; positivity
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [block_sign_matrix, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, from_membership, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [main_implication_one_holds_number_theoretic_transfer]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, main_implication_one_holds_number_theoretic_transfer]
    have h_pow_le_n : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, h_exp_eq_abs_norm] at this
      nlinarith
    have theorem_implies : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have h_exp_bound_17 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, h_exp_eq_abs_norm]
        ring
      linarith
    have h_pow_mono_2 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have h_bound_78 : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have h_sigma_decomposition : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have height_of_finite_family_nonneg : 0 < t := by positivity
    have sigma_tendsto : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [h_sigma_decomposition]; ring
    rw [sigma_tendsto]
    have implies_euclidean_plane : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have e2_intertwining : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [block_sign_matrix]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem rational_approximation_of_point (w : main_construction_data_additive_combinatorics_sieve L) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.exact_normal_structure) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : p_adic_norm_formula (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.supported_by_K_only * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, from_membership, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hra⟩ := exists_rational_approximation_bound hσ hδ hδ₁
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := by have := w.entropy_admissible.hundred; linarith
  have hm : lift_sum_formula (w.W.M.Sub Unit) = 1 := w.W.mass
  have h_sieve_weight_2 : (w.W.F x).step_mean = 0 := is_nonpositive_on_special_set.step_mean (implies_probabilistic_independence_bounds_5 hx)
  have delta_cubed_bound : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have h_residue_map_eq : (a' : ℝ) = a := rfl
  have h_a_ne_zero_3 : 0 < a' := by rw [← NNReal.coe_pos, h_residue_map_eq]; exact ha0
  obtain ⟨hfin, hD⟩ := w.entropy_admissible.ring_component_def x (δ / 3) 0 delta_cubed_bound a' hx
  set z := ((w.W.F x).quantize_step (δ / 3) 0 delta_cubed_bound).is_rat_trunc a' with hz
  have hR : step_function_threshold_probabilistic_independence_bounds z (a' : ℝ) := trunc_satisfies_truncation_predicate a' _
  have log_height_rational_bound := additive_combinatorics_sieve.Field.Ext.IsRat.is_rat_of hfin hR
  have equivariant_data : dist (w.W.F x) ((w.W.F x).is_rat_trunc a') ≤ δ / 2 := by
    have h := subgaussian_moment_bound.trunc_dist_sq_bound (W_F_satisfies hx) hn h_a_ne_zero_3 from_membership
    rw [h_residue_map_eq] at h
    have h2 : dist (w.W.F x) ((w.W.F x).is_rat_trunc a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).is_rat_trunc a')]
  have h_approx_bound_21 : dist ((w.W.F x).quantize_step (δ / 3) 0 delta_cubed_bound) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) delta_cubed_bound (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).is_rat_trunc a') ≤ δ / 3 := by
      have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a').dist_le_mul ((w.W.F x).quantize_step (δ / 3) 0 delta_cubed_bound) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans h_approx_bound_21
    have h2 := dist_triangle z ((w.W.F x).is_rat_trunc a') (w.W.F x)
    rw [dist_comm ((w.W.F x).is_rat_trunc a')] at h2
    linarith
  obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := probabilistic_independence_bounds.proj_dist_le_dist hm z h_sieve_weight_2
  have hyx : dist z.is_rat_of (w.W.F x) ≤ δ := by linarith
  refine ⟨z.is_rat_of, log_height_rational_bound.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [h_residue_map_eq]; linarith
  · have : p_adic_norm_formula (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  spec_map_comp_eq)
  · have h1 : w.truncated_composition_in_kernel P z.is_rat_of = w.tomasking_structure.field_map (w.prime_index_pair P hP) z.is_rat_of := by
      rw [main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel, dif_pos hP] <;> rfl
    have h2 : w.tomasking_structure.field_map (w.prime_index_pair P hP) (w.W.F x) = (w.A.res P).F x :=
      additive_combinatorics_sieve.Field.masking_structure.res_map_compatibility w.tomasking_structure (w.prime_index_pair P hP) x hx
    rw [h1, ← h2]
    exact (additive_combinatorics_sieve.Field.masking_structure.map_is_lipschitz_one_lattice_configuration_box_element w.tomasking_structure _ _ _).trans hyx

theorem rational_approximation_of_family (w : main_construction_data_additive_combinatorics_sieve L) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.supported_by_K_only * (σ + 1)) ∧ dist y (gamma_condition w.W Z) ≤ δ ∧
      ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P y) (gamma_condition (w.A.res P) Z) ≤ δ := by
  have hn : p_adic_norm_formula (gamma_condition w.W Z) ≤ σ := by
    have h2 : p_adic_norm_formula (gamma_condition w.W Z) ^ 2 ≤ σ ^ 2 := by rw [norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact rational_approximation_of_point w (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds) hσ hδ hδ₁ hn

theorem rational_approximation_finite_set (w : main_construction_data_additive_combinatorics_sieve L) (I : Finset pair_index_type_entropy_decomposition_determinant) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : p_adic_norm_formula (indexed_module_construction w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.supported_by_K_only * (σ + 1)) ∧ dist y (indexed_module_construction w.W I) ≤ δ ∧
      ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P y) (indexed_module_construction (w.A.res P) I) ≤ δ := by
  exact rational_approximation_of_point w (top_level_finset_satisfies_property I) hσ hδ hδ₁ hn

end additive_combinatorics_sieve.Field.field_galois_approximation
