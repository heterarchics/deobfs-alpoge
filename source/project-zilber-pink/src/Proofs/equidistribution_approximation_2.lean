module
public import Proofs.bounded_sum_collapse
public import Proofs.modular_sieve_decomposition
public import Proofs.sieve_distance_bounds
public import Proofs.degree_height_bounds
public import Proofs.rational_scalar_approx
public import Proofs.modular_galois_extension
public import Proofs.convolution_approximation_bound
public import Proofs.local_distance_bound
public import Proofs.analytic_bound_rational
public import Proofs.rational_expression_bound
public import Proofs.additive_sieve_inequalities
public import Proofs.coprime_matrix_submodule
public import Proofs.sieve_mass_height_bound
public import Proofs.step_function_lipschitz_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

set_option maxHeartbeats 800000 in
theorem field_galois_rat_approximation : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : saturation_set → ZMod q₀) (Y : saturation_set → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    ultrafilter_growth_data ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    proper_analytic_action_data (pair_height_add X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : saturation_set → ZMod ((P : ℕ) ^ 1), exceptional_set_density_prop (delta_i S) E (inv_apply_2 X) →
      dist (w.A.field_map P y) (w.convolution_decomposition_under_partition P (fun μ => f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : saturation_set → ZMod ((P : ℕ) ^ 1), proper_analytic_action_data (pair_height_add E E₀) ∧
      ∀ v : ℕ, v < k → exceptional_set_density_prop (delta_i S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (inv_apply_2 (coprimality_of_Z_up X fun o => -(v : ℤ) * inv_apply_2 Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.weight_exception_sum_bound (S ^ 9)⁻¹ fun P => ∀ E E₀ : saturation_set → ZMod ((P : ℕ) ^ 1), proper_analytic_action_data (pair_height_add E E₀) →
        (∀ v : ℕ, v < k → exceptional_set_density_prop (delta_i S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (inv_apply_2 (coprimality_of_Z_up X fun o => -(v : ℤ) * inv_apply_2 Y o))) →
        dist (w.A.field_map P u) (w.convolution_decomposition_under_partition P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E) ⊞₂
          w.convolution_decomposition_under_partition P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc h_log_le_4 log_witness_bound h_tower_2 linear_le_tower hfm hfl hfμ bilinear_form_sub_left hPl k_at_least_three
    algebra_map_mem_2 h_q_plus_one_bound h_log_eq hB he hXY hy hR₀ hf₀ h_rat_bound_3 h_rat_bound_2 h_lift_preserves_pair
  have hS : 100 ≤ S := hreg.1
  have h_s_upper_bound : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have kernel_nonzero : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero
  have l_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_tower_2
  have h_last_bound_4 : 0 < l := by linarith
  have h_log_le_self : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := log_witness_bound P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log h_last_bound_4 h3
    linarith
  have from_membership : 1 ≤ k := by omega
  have h_k_le_d : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_q_plus_one_bound
  obtain ⟨z, N, h_approx_10, hzint, hN, h_unit_cond, h_fixed_point, h_extra_45⟩ := approximate_rational_scalar_multiple w.f_prime_additive hy l_ne_one
  set R : ℕ := N + 1 with r_def
  have h_coord_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [r_def]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [r_def]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [r_def]
  have h_eventually_bound : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [r_def]
    nlinarith
  choose g h_g_le_x h_fiberwise_renaming using fun v : Fin k => modular_galois_extension hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.finite_step_range_condition (g v • z) := fun v => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact h_approx_10.map_submodule_by_linear _
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g v • z) R := fun v => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_bounded h_coord_2 _
  set E := symmetry_extension.mk_elstructure_from_family (fun v => g v • z) R hfin hint with h_e_def_2
  have he_apply : ∀ v, E.z v = g v • z := fun v => rfl
  have h_eval_factorization : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have h_taylor_eq : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have h_matrix_eq : (E.is_real_vector : ℝ) = k * R := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h_taylor_eq]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [he_apply, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, entropy_structure.degree_invariant_under_torsor _ _ h_approx_10]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_continuous_bound
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.local_height_error_bound 2000 E p ≤ M₀ := by
    intro p hp
    unfold entropy_structure.local_height_error_bound
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h_matrix_eq, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left h_fixed_point (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have log_nonneg_11 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_log_nonneg_3 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have h_log_bound_27 : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left h_q_plus_one_bound]
    linarith
  have ht_log_bound : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le from_membership
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have cone_satisfaction := local_distance_bound w ω E Q (hnb _ h_log_bound_27) fun v => hnb _ (ht_log_bound v)
  have h_log_cubed_eq_3 : ((k : ℝ) + 1) * (4 * ((E.is_real_vector : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [h_matrix_eq]
    exact analytic_bound_kR_log_over_Lambda hS h_s_upper_bound hΛ hLc hL2 (by linarith) algebra_map_mem_2 hR1 h_eventually_bound l_ne_one linear_le_tower hB hQR h_log_eq
  have h_inv_bound : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) h_rat_bound_3
  obtain ⟨P₁, hP₁, deriv_bound, h_below_average⟩ := prime_weight_structure.weight_exception_sum_bound.witness_bound ω cone_satisfaction (by linarith) f₀ hf₀ h_rat_bound_3
  have f0_le_two_e : f₀ P₁ ≤ 2 * e := by
    refine le_trans h_below_average ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).1.1
  have hY : Loc Y := (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).2.1.1
  have h_log_house_bound_6 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => chain_of_inequalities_additive_combinatorics_sieve hS hL2 hLc h_tower_2 (hPl P hP) (log_witness_bound P hP) h_k_le_d algebra_map_mem_2
  have hprime : ∀ P ∈ ω.S, (∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat P E' →
        dist (w.A.field_map P ((E.h w.A.mass).box_sum_over_finite_set (imag_det_def ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.field_map P ((E.h w.A.mass).box_sum_over_finite_set (imag_det_def (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1) →
      ∀ {E₁ E₂ : saturation_set → ZMod ((P : ℕ) ^ 1)}, proper_analytic_action_data (pair_height_add E₁ E₂) →
      (∀ v : ℕ, v < k → exceptional_set_density_prop (delta_i S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (inv_apply_2 (coprimality_of_Z_up X fun o => -(v : ℤ) * inv_apply_2 Y o))) →
      dist (w.A.field_map P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.box_sum_over_finite_set (imag_det_def ((Q : ℤ), 1))).is_rat_of))
          (w.convolution_decomposition_under_partition P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₁) ⊞₂
            w.convolution_decomposition_under_partition P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (imag_det_def (-((v : ℕ) : ℤ), 1))) - p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP h_deg_le E₁ E₂ hE apply_extension
    have log_height_upper_bound_height_bounds_and_monotonicity := h_log_house_bound_6 P hP
    exact main_inequality_with_energy_bound w k_at_least_three (by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity.1) hfm l_ne_one hfl hfμ bilinear_form_sub_left log_height_upper_bound_height_bounds_and_monotonicity.2.1 log_height_upper_bound_height_bounds_and_monotonicity.2.2.1 hX hY (hf₀ P)
      (h_rat_bound_2 P hP) h_extra_45 g h_g_le_x E he_apply h_eval_factorization h_taylor_eq h_q_plus_one_bound h_deg_le hE apply_extension
  set F := E.box_sum_over_finite_set (imag_det_def ((Q : ℤ), 1)) with h_theta_zero_linear
  have hoff := symmetry_extension.existence_special_elstructure E h_eval_factorization h_q_plus_one_bound
  have h_fund_domain_finite : w.A.finite_step_range_condition F := matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure E.fin _
  have h_ring : step_function_threshold_probabilistic_independence_bounds F E.is_real_vector := Lift.integrality_transfer (euclidean_step_telescoping_bounds.bound_at_infinity E hoff)
  have obtain_decomp : ∀ v, (E.z v).step_mean = z.step_mean := fun v => by
    rw [he_apply, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]
  have h_measurable_3 : |F.step_mean| ≤ 2 * k := by
    rw [h_theta_zero_linear, euclidean_step_telescoping_bounds.equals_sum E hoff, Finset.sum_congr rfl (fun v _ => obtain_decomp v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_unit_cond (Nat.cast_nonneg _)
  have log_height_rational_bound := IsRat.smul w.f_prime_additive (IsRat.is_rat_of w.f_prime_additive h_fund_domain_finite h_ring) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps] at log_height_rational_bound
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ h_last_bound_4.le, one_div]
  rw [hc] at log_height_rational_bound
  have exists_compatible_beta : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_decomposition_9, split_pair_snd⟩ := h_lift_preserves_pair P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ deriv_bound h_decomposition_9 split_pair_snd).2
  have frame_condition := main_degree_upper_bound w.f_prime_additive E from_membership (by omega : 1 ≤ R) h_q_plus_one_bound h_taylor_eq hH h_eval_factorization
  have h_sum_eq_9 : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_fixed_point (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have h_sum_bound_4 := rational_expression_upper_bound hS hL2 hLc h_tower_2 h_log_le_self (hf₀ P₁) ha h_log_nonneg_3 h_log_eq h_k_le_d algebra_map_mem_2 hR1 h_eventually_bound
  rw [div_le_iff₀ exists_compatible_beta] at h_sum_bound_4
  have hsz₁ := h_log_house_bound_6 P₁ hP₁
  refine ⟨_, f₀, log_height_rational_bound.mono ?_ ?_, hf₀, ?_, prime_weight_structure.weight_exception_sum_bound.mono ω cone_satisfaction h_log_cubed_eq_3 fun P hP h_deg_le E₁ E₂ hE apply_extension => ?_⟩
  · rw [h_matrix_eq, div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_beta]
    have h1 : (k : ℝ) * R + |F.step_mean| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_eventually_bound (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left l_ne_one (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 exists_compatible_beta.le
    linarith
  · generalize hI1 : (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) = full_sum_bounds_and_degree_inequality at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = doubled_fin at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_beta]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_log_nonneg_3
    have hmid : Real.log Q * (2 * full_sum_bounds_and_degree_inequality / l - doubled_fin / l) * (k * l) = Real.log Q * (k * (2 * full_sum_bounds_and_degree_inequality - doubled_fin)) := by
      field_simp
    have exp_nilpotent_intertiner : (B + Real.log Q * (2 * full_sum_bounds_and_degree_inequality / l - doubled_fin / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * full_sum_bounds_and_degree_inequality / l - doubled_fin / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [exp_nilpotent_intertiner, hmid]
    try rw [← h_theta_zero_linear] at frame_condition
    try rw [← h_theta_zero_linear] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP h_deg_le hE apply_extension).1
    linarith [(h_log_house_bound_6 P hP).2.2.2.1]

end additive_combinatorics_sieve
