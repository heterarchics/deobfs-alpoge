module

public import Proofs.empty_module_14
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.swap_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

theorem swap (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) →
      D.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) →
    ∃ D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.finite_step_range_condition (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨c_prime, h_deriv_bound_4⟩ := approximation_bounds_3.main_bound_variant hS c₁
  refine ⟨max c_prime (max c₁ 30), ?_⟩
  intro c hc w sc g parameter_constraints_main h_continuous_on_2 Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ gauge_maps_and_lattice_decompositions hCS J k ν hk hν σ' hσ' hi hypothesis_2 hhi R
    hR1 prop_preserved_equiv valuation_compat B' Z h_omega_bound_2 D coproduct_pair_prop hDz hr1_argument
  have hc1 : c_prime ≤ c := le_trans (le_max_left _ _) hc
  have h_c1_le_c_2 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have c_ge_thirty : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) parameter_constraints_main.2.2.2.1
  have h_pow_le_g_2 : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ h_continuous_on_2
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have h_power_bound_7 : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ analytic_approx h_c1_le_c_2) (le_trans h_pow_le_g_2 (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)))
  have t_le_l30 : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ analytic_approx c_ge_thirty) h_pow_le_g_2
  have h_inv_le_o : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) h_power_bound_7
  have h_o_nonneg : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have h_eq_image : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have h_inv_g4_le_one : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ wronskian_valuation_bounds_2)
  have t_pow_le_truncation : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have h_sigma_nonneg : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have h_sigma_prop : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ hi := le_trans h_sigma_nonneg hypothesis_2
  have h_sigma_diff_supported : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have h_alg_map_mem : (k : ℝ) ≤ sc.G := le_trans hk (le_trans t_pow_le_truncation h_ideal_gen_prop)
  have h_card_bound_25 : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul h_alg_map_mem h_sigma_diff_supported h_sigma_nonneg (by linarith)
      _ = sc.G ^ 3 := by ring
  have h_nth_injective : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  obtain ⟨proper_analytic_data_4, h_mem_z, h_indep_59⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_omega_bound_2
  have hfo : ∀ {M : σ → ℕ} (V : product_finite_type → Box M), measurable_wrt (zmod_from_box_at_index e V) V := fun V ω ω' h => by
    show (fun x => V ω (pl_or_aux_to_sigma e x)) = (fun x => V ω' (pl_or_aux_to_sigma e x))
    rw [h]
  have hind : Indep (zmod_from_box_at_index e Z) (zmod_from_box_at_index e B') := h_indep_59.symm.mono (hfo Z) (hfo B')
  have card_bound_12 : Fintype.card (Pl ⊕ h_pl_type) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have log_bound_6 : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : product_finite_type → Box M, Loc V → H (zmod_from_box_at_index e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (zmod_from_box_at_index e V) := hV.pair_relation_base (hfo V)
    refine le_trans (additive_combinatorics_sieve.entropy_upper_bound_log_card hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have nonvanishing_log_representation : ∀ x : Pl ⊕ h_pl_type, Real.log (M (pl_or_aux_to_sigma e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => nonvanishing_log_representation x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_geom_decay_ne_zero : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ Fintype.card σ := by exact_mod_cast card_bound_12
      linarith
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ h_pl_type) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right h_geom_decay_ne_zero valuation_subring_integral
      _ ≤ sc.T ^ 2 := by nlinarith
  have log_bound_26 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have valuation_bound_submodule_2 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_val_integrality : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.q_lower_bound α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right valuation_bound_submodule_2.le (one_le_pow₀ analytic_approx)
      linarith
    exact le_trans (Real.log_le_log valuation_bound_submodule_2 h_val_integrality) (hCS.log_q_bound_4 α)
  obtain ⟨hsum, h_main_goal_2⟩ := approximation_bounds_3.tower_sum_and_bound w (zmod_from_box_at_index e Z) (zmod_from_box_at_index e B') hind.1 hind.2.1 hind hT t_le_l30
    (log_bound_6 log_bound_26 Z h_mem_z.1) (log_bound_6 hCS.log_q_bound_4 B' proper_analytic_data_4.1) hi.toNNReal (by rw [hti]; exact h_nth_injective)
  have coeff_bound_3 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right kernel_preservation_bounded_height_polynomials_and_eigenform_exi h_inv_g4_le_one
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul h_sigma_prop (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) h_sigma_nonneg
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have h_bounded_by_one : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨gamma_in_level3_implies, h_lifted_comm, h_lifted_sums_comm_2, h_lifted_sum_comm, h_lifted_sums_comm, h_comm_of_lifted_sums⟩ := approximation_bounds_3.approximation_existence_with_bounds h_main_goal_2 h_bounded_by_one coeff_bound_3
  rw [hti] at h_lifted_sum_comm h_lifted_sums_comm h_comm_of_lifted_sums
  rw [← hsum] at h_lifted_sums_comm h_comm_of_lifted_sums
  have h_top_val_bound : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have h_implication : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right h_sigma_nonneg h_implication
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right h_sigma_nonneg h_eq_image
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R ∧ w.A.finite_step_range_condition z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have h_intro_var_28 := h_deriv_bound_4 c hc1 w sc g parameter_constraints_main h_continuous_on_2 e st m l L q₀ N Q gauge_maps_and_lattice_decompositions hCS J (ν u) (hν u) (shifted_pair B' Z) h_omega_bound_2
    obtain ⟨z, hzI, h_factorization_2, h_fixed_point_3, h_extra_34, h_cross_block⟩ := approximation_bounds_3.approximation_existence_with_bounds h_intro_var_28 hσ' h_top_val_bound
    refine ⟨z, hzI, h_factorization_2, ?_, h_extra_34, ?_⟩
    · exact le_trans h_fixed_point_3 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) h_o_nonneg
      linarith
  choose generator_map_basis_enumeration_generator_decomposition hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) gamma_in_level3_implies generator_map_basis_enumeration_generator_decomposition v with hz'
  have h_eval_vanishes : z' (Fin.last k) = gamma_in_level3_implies := by simp [hz']
  have coeff_complex_height_bound : ∀ u : Fin k, z' u.castSucc = generator_map_basis_enumeration_generator_decomposition u := fun u => by simp [hz']
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' v) (D.R v) := by
    intro v
    rw [coproduct_pair_prop v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [h_eval_vanishes]; exact h_lifted_comm
    · rw [coeff_complex_height_bound]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.reduced_matrix_construction, z', D.R, hint⟩, rfl, coproduct_pair_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.finite_step_range_condition (z' (Fin.last k))
      rw [h_eval_vanishes]; exact h_lifted_sums_comm_2
    · show w.A.finite_step_range_condition (z' u.castSucc)
      rw [coeff_complex_height_bound]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [h_eval_vanishes]
      exact le_trans h_lifted_sum_comm (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [coeff_complex_height_bound]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [coeff_complex_height_bound]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [h_eval_vanishes]
    have h := mul_le_mul_of_nonneg_left h_inv_le_o kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [h_eval_vanishes, hr1_argument, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left h_inv_le_o kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) h_o_nonneg
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [coeff_complex_height_bound]; exact (hzf u).2.2.2.2

end spectral_character_approximation.global_zeta_properties.swap_approximation
