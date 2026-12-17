module
public import Proofs.norm_coverage_condition
public import Proofs.galois_twist_approximation
public import Proofs.diophantine_approximation_frame
public import Proofs.galois_approximation_props
public import Proofs.structured_object_existence
public import Proofs.diophantine_power_estimate
public import Proofs.frobenius_scalar_action
public import Proofs.house_discriminant_bound
public import Proofs.power_decay_inequality
public import Proofs.frobenius_ideal_structure
public import Proofs.field_ext_reduction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace field_parameter_bounds_2

theorem field_setup_parameter_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (hc : 1 ≤ c) :
    100 ≤ r_val ∧ 2 ≤ g.β ∧ 1 ≤ prime_power_exponent p ∧ prime_power_exponent p ≤ r_val ∧ r_val⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.h_lower_bound_17
  have analytic_approx_3 : (1 : ℝ) ≤ r_val := by linarith
  have eval2_homogeneous_scaling_compatible_embedding_lifting : r_val ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have tensor_eval_eq_one : (1 : ℝ) ≤ sc.T := analytic_approx_3.trans eval2_homogeneous_scaling_compatible_embedding_lifting
  have hβ : sc.T ^ c ≤ g.β := K.jacobian_u_bound_exp.1.2.2.2.1
  have h_continuous_4 : sc.T ≤ sc.T ^ c := le_self_pow₀ tensor_eval_eq_one (by omega)
  have hP1 : (1 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : prime_ideal_conductor p ≤ Fintype.card w.D := by
    have h1 := (absNorm_equals_prime_pow_degree p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.tomasking_structure.card_equals_finrank
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.h_eta_pos_3, g.eta_bound_5.trans (by norm_num)⟩
  calc prime_power_exponent p = (prime_ideal_degree p : ℝ) ^ (prime_ideal_conductor p - 1) := rfl
    _ ≤ (prime_ideal_degree p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ r_val := K.valuation_nonneg_pow_valuation_int_part_algebraic_laws

end field_parameter_bounds_2

theorem replacement_inequality_sigma_nontrivial (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_open_cover : K.bounded_family_condition algebraic_closure_Q_in_C a, (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * r_val ^ 2 →
      K.good_norm_condition (algebraic_closure_Q_in_C x) → K.good_norm_condition (algebraic_closure_Q_in_C y) → (algebraic_closure_Q_in_C y : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.good_norm_condition (algebraic_closure_Q_in_C (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      is_trivial_section (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * prime_power_exponent p →
      hi * prime_power_exponent p ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X))
                         (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 (pos α))
                           fun α => X (pos α))) ≤
        fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X))
          (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (Function.update pos α₀ y α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 _)
            fun α => X (Function.update pos α₀ y α))) + r_val ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := main_existence_with_nontrivial_automorphism hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ term_sytkvn
    h_bound_66 hhi filtered_set_2 h_im_bound h_scaled_bound_16 pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_filter_eq h_identity_fixes_period h_intermediate_bound_2 log_ratio_bound_snd hq
  obtain ⟨σ₀, _, _, witt_vector_root_data, _, _, hp_decomp, _, _, N, _, h_sigma_map_2, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_dual_deriv, root_field_bound, h_delta_bound_10, h_d_bound,
    galois_stab_conclusion, h_exists_27, h_result_17⟩ := hB c hc cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ
    term_sytkvn h_bound_66 hhi filtered_set_2 h_im_bound h_scaled_bound_16 pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_filter_eq h_identity_fixes_period h_intermediate_bound_2 log_ratio_bound_snd hq
  obtain ⟨h_sc_lower_bound, h_norm_sq, h_q_plus_one_bound, pair_second_component, h_bounded_dependence_3, h_cc_nonzero, eta_le_one_2⟩ := field_parameter_bounds_2.field_setup_parameter_bounds K (by omega)
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_hi_sq_le : 2 ≤ hi := by linarith
  have valuation_subring_integral : 0 < r_val := by linarith
  have h_log_height_nonneg_2 : 0 ≤ prime_power_exponent p := by linarith
  have hτ : S.E.signed_divisors.τ = S.D.signed_divisors.τ := root_field_bound.trans h_dual_deriv.symm
  have exp_nilpotent_intertiner : 1 ≤ Real.exp g.η := Real.one_le_exp h_cc_nonzero.le
  have h_exp_lower_bound_2 : Real.exp g.η ≤ r_val :=
    (Real.exp_le_exp.mpr eta_le_one_2).trans (by linarith [Real.exp_one_lt_d9])
  have h_card_bound_28 : r_val ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have beta_ne_zero : 0 ≤ g.β := by linarith
  have h_exp_bound_13 : prime_power_exponent p * hi ≤ g.β * r_val ^ 3 := by
    calc prime_power_exponent p * hi ≤ r_val * (g.β * r_val ^ 2) := mul_le_mul pair_second_component hhi (by linarith) valuation_subring_integral.le
      _ = g.β * r_val ^ 3 := by ring
  set shifted_family : ℝ≥0 := lo.toNNReal with shifted_family_2
  set HI : ℝ≥0 := (prime_power_exponent p * hi).toNNReal with def_hi_nnreal
  have effective_transfer_hyp : (shifted_family : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2
  have h_prod_not_in_d : (HI : ℝ) = prime_power_exponent p * hi := Real.coe_toNNReal _ (mul_nonneg h_log_height_nonneg_2 (by linarith))
  have h_one_le_hi : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_prod_not_in_d, NNReal.coe_one]; nlinarith
  have shifted_family_bound : (shifted_family : ℝ) ≤ g.β * S.r_val ^ 2 := by rw [effective_transfer_hyp, hT]; linarith
  have left_kernel_of_one_minus_eps := S.diophantine_approximation_bound_diophantine_approximation_estimates hτ shifted_family HI (by rw [effective_transfer_hyp, h_delta_bound_10]) shifted_family_bound h_one_le_hi
    (by rw [h_prod_not_in_d, h_d_bound]; exact le_mul_of_one_le_left (by linarith) h_q_plus_one_bound)
    (by rw [h_prod_not_in_d]; exact h_exp_bound_13.trans (mul_le_mul_of_nonneg_left h_card_bound_28 beta_ne_zero))
  have h_level_relation := S.iterated_99_composition S.D.def_height_bounds_and_constructions_2 shifted_family HI S.D.extended_sum_with_sigma S.D.def_height_bounds_and_constructions_5 left_kernel_of_one_minus_eps (by rw [effective_transfer_hyp]; exact term_sytkvn) shifted_family_bound (by rw [effective_transfer_hyp, galois_stab_conclusion])
    (by rw [effective_transfer_hyp, h_exists_27]; exact h_bound_66.trans (le_mul_of_one_le_left (by linarith) exp_nilpotent_intertiner)) h_one_le_hi
    (by rw [h_prod_not_in_d, h_result_17, mul_comm]; exact log_ratio_bound_snd)
    (by rw [h_prod_not_in_d]; exact h_exp_bound_13.trans (mul_le_mul_of_nonneg_left h_card_bound_28 beta_ne_zero)) (by rw [h_prod_not_in_d, hT]; exact h_exp_bound_13)
    (by rw [h_prod_not_in_d, effective_transfer_hyp, hC, mul_comm (prime_power_exponent p) hi]; exact_mod_cast hq)
  have hswap := S.exponential_sum_inequality hτ (by rw [hT]; exact h_bounded_dependence_3) eta_le_one_2
    (by rw [h_d_bound, h_exists_27, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [h_exists_27, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [h_exists_27, hT]
      calc Real.exp g.η * hi ≤ r_val * (g.β * r_val ^ 2) := mul_le_mul h_exp_lower_bound_2 hhi (by linarith) valuation_subring_integral.le
        _ = g.β * r_val ^ 3 := by ring)
  have hcomm : fin_sum_inclusion S.D.def_height_bounds_and_constructions_2 S.E.def_height_bounds_and_constructions_2 = fin_sum_inclusion S.E.def_height_bounds_and_constructions_2 S.D.def_height_bounds_and_constructions_2 := by unfold normed_smul_metric_space.fin_sum_inclusion; rw [dist_comm]; ring
  have h2 := double_neg31_le_neg30 (r_val := r_val) (by linarith)
  have key : fin_sum_inclusion (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ fin_sum_inclusion (S.Φ S.D.c₀) (w.field_map p S.u') + r_val ^ (-30 : ℤ) := by
    rw [hT] at h_level_relation hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem replacement_inequality_sigma_trivial (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_open_cover : K.bounded_family_condition algebraic_closure_Q_in_C a, (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * r_val ^ 2 →
      K.good_norm_condition (algebraic_closure_Q_in_C x) → K.good_norm_condition (algebraic_closure_Q_in_C y) → (algebraic_closure_Q_in_C y : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.good_norm_condition (algebraic_closure_Q_in_C (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      is_trivial_section (g := g) a x y 1 lo hi → lo ≤ lo' → prime_power_exponent p * hi ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * prime_power_exponent p →
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X))
                         (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 (pos α))
                           fun α => X (pos α))) ≤
        fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X))
          (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (Function.update pos α₀ y α)) (K.weak_norm_gives_coverage fun α => h_open_cover.2 _)
            fun α => X (Function.update pos α₀ y α))) + r_val ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := main_existence_with_trivial_automorphism hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ term_sytkvn
    h_bound_66 hhi filtered_set_2 h_im_bound h_scaled_bound_16 pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_filter_eq h_identity_fixes_period h_proof_term hq log_ratio_bound_snd
  obtain ⟨σ₀, _, _, witt_vector_root_data, _, _, hp_decomp, _, _, N, _, h_sigma_map_2, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_dual_deriv, root_field_bound, h_delta_bound_10, h_d_bound,
    galois_stab_conclusion, h_exists_27, h_result_17, hQ⟩ := hB c hc cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ h_special_eigvec_2 h_open_cover hcard X hX existence_special_eigenvector x y lo hi hxy hσ
    term_sytkvn h_bound_66 hhi filtered_set_2 h_im_bound h_scaled_bound_16 pos hpos depth_bound_hypothesis α₀ hα₀ hy lo' hi' h_filter_eq h_identity_fixes_period h_proof_term hq log_ratio_bound_snd
  obtain ⟨h_sc_lower_bound, h_norm_sq, h_q_plus_one_bound, pair_second_component, h_bounded_dependence_3, h_cc_nonzero, eta_le_one_2⟩ := field_parameter_bounds_2.field_setup_parameter_bounds K (by omega)
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_beta_sq_le_lo : 2 ≤ lo := by linarith
  have valuation_subring_integral : 0 < r_val := by linarith
  have h_log_height_nonneg_2 : 0 ≤ prime_power_exponent p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_cc_nonzero.le)
  have kron_delta_eq_one : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.eta_bound_5]
  have h_card_bound_28 : r_val ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have beta_ne_zero : 0 ≤ g.β := by linarith
  have h_exp_bound_13 : prime_power_exponent p * hi ≤ g.β * r_val ^ 3 := by
    calc prime_power_exponent p * hi ≤ r_val * (g.β * r_val ^ 2) := mul_le_mul pair_second_component hhi (by linarith) valuation_subring_integral.le
      _ = g.β * r_val ^ 3 := by ring
  set shifted_family : ℝ≥0 := lo.toNNReal with shifted_family_2
  have effective_transfer_hyp : (shifted_family : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2
  have shifted_family_bound : (shifted_family : ℝ) ≤ g.β * S.r_val ^ 2 := by rw [effective_transfer_hyp, hT]; linarith
  have left_kernel_of_one_minus_eps := S.field_bound_with_norm_condition h_dual_deriv hQ shifted_family (by rw [effective_transfer_hyp, h_delta_bound_10]) shifted_family_bound (by rw [h_d_bound]; linarith)
  rw [h_d_bound] at left_kernel_of_one_minus_eps
  set HI : ℝ≥0 := (prime_power_exponent p * hi).toNNReal with def_hi_nnreal
  have h_prod_not_in_d : (HI : ℝ) = prime_power_exponent p * hi := Real.coe_toNNReal _ (mul_nonneg h_log_height_nonneg_2 (by linarith))
  have h_one_le_hi : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_prod_not_in_d, NNReal.coe_one]; nlinarith
  have h_theta_4 : Real.exp (-g.η) * lo * prime_power_exponent p ≤ prime_power_exponent p * hi := by
    calc Real.exp (-g.η) * lo * prime_power_exponent p ≤ 1 * hi * prime_power_exponent p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem h_bound_66 h_lo_nonneg_2 zero_le_one) h_log_height_nonneg_2
      _ = prime_power_exponent p * hi := by ring
  have h_level_relation := S.iterated_99_composition S.iterated_map_element shifted_family HI S.D.extended_sum_with_sigma S.D.def_height_bounds_and_constructions_5 left_kernel_of_one_minus_eps (by rw [effective_transfer_hyp]; exact term_sytkvn) shifted_family_bound (by rw [effective_transfer_hyp, galois_stab_conclusion])
    (by rw [effective_transfer_hyp, h_exists_27]; exact h_proof_term) h_one_le_hi
    (by rw [h_prod_not_in_d, h_result_17]; exact log_ratio_bound_snd.trans h_theta_4)
    (by rw [h_prod_not_in_d]; exact h_exp_bound_13.trans (mul_le_mul_of_nonneg_left h_card_bound_28 beta_ne_zero)) (by rw [h_prod_not_in_d, hT]; exact h_exp_bound_13)
    (by rw [h_prod_not_in_d, effective_transfer_hyp, hC]; exact_mod_cast hq)
  have hswap := S.field_approximation_error_bound h_dual_deriv hQ (by rw [hT]; exact h_bounded_dependence_3) eta_le_one_2 (by rw [h_result_17, h_delta_bound_10]; exact log_ratio_bound_snd)
    (by
      rw [h_delta_bound_10]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 h_q_plus_one_bound)
    (by
      rw [h_delta_bound_10, hT]
      calc Real.exp (-g.η) * lo * prime_power_exponent p ≤ 1 * (g.β * r_val ^ 2) * r_val :=
            mul_le_mul (mul_le_mul hem (h_bound_66.trans hhi) h_lo_nonneg_2 zero_le_one) pair_second_component h_log_height_nonneg_2 (by positivity)
        _ = g.β * r_val ^ 3 := by ring)
  have hcomm : fin_sum_inclusion (w.field_map p S.u') (S.Φ S.D.c₀) = fin_sum_inclusion (S.Φ S.D.c₀) (w.field_map p S.u') := by
    unfold normed_smul_metric_space.fin_sum_inclusion; rw [dist_comm]; ring
  have h2 := double_neg31_le_neg30 (r_val := r_val) (by linarith)
  have key : fin_sum_inclusion (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ fin_sum_inclusion (S.Φ S.D.c₀) (w.field_map p S.u') + r_val ^ (-30 : ℤ) := by
    rw [hT] at h_level_relation hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
