module

public import Proofs.zmod_tuple_bijections
public import Proofs.three_point_sieve
public import Proofs.zmod_gauss_sum_tail_bound
public import Proofs.modular_polynomial_bounds
public import Proofs.modular_poly_evaluation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

open spectral_character_approximation.modular_polynomial_evaluation_bounds

section indexing_map_density_and_fiber_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem filter_approximation_with_sign {sc : sieve_parameter_context} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.field_sieve_data sc (Q i) a) {B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q} (hB : uniform_random_variable B) {K : ℝ} (hK : 0 < K)
    (hF : modulus_growth_condition_sieve_constructions K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, exceptional_set_density_prop τ' (E' α) (lift_vec_to_O fun o => zmod_polynomial_update b (B o) α)) →
        dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => zmod_polynomial_update b (B o) α)))
          (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.parallel_set P sc.n a (E' α)) ≤ err)
    (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n)) (hE : valid_modular_assignment sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.field_map P ((filter_construction_from_bijective (κ := κ) J (some b)).Y B))
        ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
          cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
          cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).step_mean = 0 := by
  classical
  have proper_analytic_data_20 : uniform_random_variable fun o α =>
      zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    independent_family_measure.indep_equiv_map hE.1 (Equiv.ofBijective _ (zmod_polynomial_update_bijective (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have apply_extension : ∀ α : is_norm_on_R2 κ m, exceptional_set_density_prop τ' (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (lift_vec_to_O fun o => zmod_polynomial_update b (B o) α) := fun α =>
    ⟨(indep_pi_iff.1 proper_analytic_data_20).1 α, (eval_disagreement_prob_bound hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ apply_extension
  obtain ⟨𝒦, hk_small_set, hmem, hIn⟩ := exists_small_set_containing_evals (w := w) h7 (J 0).iterative_join proper_analytic_data_20
  have fiber_product_construction := weighted_sum_eq_coefficient_decomposition h7 (J 0).iterative_join b E proper_analytic_data_20 hk_small_set hmem
  have hcone : (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.parallel_set P sc.n a
      (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        mollifier_function_construction (w.sys P h7) sc.n a
          (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.core_linear_map]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    rw [Core.nnonneg_smul]
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [fiber_product_construction, ← hcone]
    exact hd
  · rw [fiber_product_construction]
    exact is_nonpositive_on_special_set.step_mean (hIn _ (hk_small_set.finsum_mem_cone fun α _ => hk_small_set.smul _ _ (hmem α)))

private theorem filter_approximation_no_sign {sc : sieve_parameter_context} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.field_sieve_data sc (Q i) a) {B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, exceptional_set_density_prop τ' (E' α) (lift_vec_to_O fun o => zmod_tuple_reverse_index (B o) α)) →
        dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => zmod_tuple_reverse_index (B o) α)))
          (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.parallel_set P sc.n a (E' α)) ≤ err)
    (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n)) (hE : valid_modular_assignment sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.field_map P ((filter_construction_from_bijective (κ := κ) J none).Y B))
        ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
          cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
          cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).step_mean = 0 := by
  classical
  set σ : is_norm_on_R2 κ m ≃ is_norm_on_R2 κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have proper_analytic_data_20 : uniform_random_variable fun o (α : is_norm_on_R2 κ m) => E (α.1, Fin.rev α.2) o := by
    have h := independent_family_measure.indep_equiv_map hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have trunc_error_bound : ∀ α, uniform_random_variable (E α) := fun α => (indep_pi_iff.1 hE.1).1 α
  have apply_extension : ∀ α : is_norm_on_R2 κ m, exceptional_set_density_prop τ' (E (α.1, Fin.rev α.2)) (lift_vec_to_O fun o => zmod_tuple_reverse_index (B o) α) := fun α =>
    ⟨trunc_error_bound _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ apply_extension
  obtain ⟨𝒦, hk_small_set, hmem, hIn⟩ := exists_small_set_containing_evals (w := w) h7 (J 0).iterative_join proper_analytic_data_20
  have fiber_product_construction := reversed_index_weighted_sum_decomposition h7 (J 0).iterative_join E trunc_error_bound hk_small_set hmem
  have hcone : (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.parallel_set P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        mollifier_function_construction (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.core_linear_map]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    rw [Core.nnonneg_smul]
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [fiber_product_construction, ← hcone]
    exact hd
  · rw [fiber_product_construction]
    exact is_nonpositive_on_special_set.step_mean (hIn _ (hk_small_set.finsum_mem_cone fun α _ => hk_small_set.smul _ _ (hmem α)))

end indexing_map_density_and_fiber_bounds

private theorem Y_at_least_one_additive_combinatorics_sieve (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h1 := (sc.scaled_component_has P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P₀ hP₀
  linarith


theorem main_filter_existence_filter_approximation_existence : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.field_sieve_data sc (Q i) a) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q), uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n)),
        valid_modular_assignment sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.field_map P ((filter_construction_from_bijective (κ := κ) J (Q_to_B v)).Y B))
            ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
              cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (Q_to_B v))) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 ∧
          (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
              cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (Q_to_B v)).step_mean = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_third_3 κ m hm1 h_m_le_theta kappa_le_theta Q _ hF _ a J B hB
  classical
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have h_e2_nonneg : sc.e ≤ (sc.T ^ 20)⁻¹ := h_infimum_bound_2.beta_T_bounds.1.1
  have term_dkpmwk : g.β⁻¹ ≤ sc.τ := h_infimum_bound_2.beta_T_bounds.1.2
  have g_nonzero_tau := sc.tau_positive_2
  have beta_ne_zero := g.beta_pos_x
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans h_third_3
  have h_applied_8 : (m : ℝ) ≤ sc.T := h_m_le_theta.trans h_scaled_bound_le_threshold
  have h_tower_bound_2 : (κ : ℝ) ≤ sc.T := kappa_le_theta.trans h_scaled_bound_le_threshold
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by simp [is_norm_on_R2]
  have h_nonneg_expression : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul h_tower_bound_2 this (by positivity) valuation_subring_integral.le
    nlinarith
  have h_scaled_bound_8 : (Fintype.card (is_norm_on_R2 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
    nlinarith
  have subgroup_index_finite : (m : ℝ) ≤ sc.G := h_applied_8.trans h_ideal_gen_prop
  have h_t_le_sq : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have mem_map_witness : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul h_applied_8 h_e2_nonneg he0.le valuation_subring_integral.le).trans h_t_le_sq
  have exp_inv_level_two := tau_m_product_bound hT he0.le h_e2_nonneg g_nonzero_tau.le sc.tau_le_bound_2 h_applied_8
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with def_tau_prime
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [def_tau_prime]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with h_k_def_2
  have hK0 : 0 < K := by positivity
  have h_tau_exists : sc.τ ≤ 1 := by linarith
  have is_compact_bi_union : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ beta_ne_zero g_nonzero_tau).1 term_dkpmwk
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ g_nonzero_tau).2 h_tau_exists
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right beta_ne_zero.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 g_nonzero_tau).2 (by linarith)
  have hY := Y_at_least_one_additive_combinatorics_sieve sc
  have algebra_map_in_graded_ideal : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have h_tau_bound_4 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := algebra_map_in_graded_ideal i
    nlinarith
  have hwt : ∀ α : is_norm_on_R2 κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have h_analytic_at_2 : ∀ b : ℤ, ∀ α : is_norm_on_R2 κ m, uniform_random_variable fun o => zmod_polynomial_update b (B o) α := fun b α =>
    (indep_pi_iff.1 (independent_family_measure.indep_equiv_map hB (Equiv.ofBijective _ (zmod_polynomial_update_bijective (κ := κ) (Q := Q) b)))).1 α
  have x_le_shift : ∀ α : is_norm_on_R2 κ m, uniform_random_variable fun o => zmod_tuple_reverse_index (B o) α := fun α =>
    (indep_pi_iff.1 (independent_family_measure.indep_equiv_map hB (Equiv.ofBijective _ (bijective_index_reversal (κ := κ) (Q := Q))))).1 α
  have M0 := main_approximation_distance_bound (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => zmod_polynomial_update (-1) (B o) α)
    (h_analytic_at_2 (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 h_scaled_bound_8 subgroup_index_finite mem_map_witness
  have gram_determinant_properties := main_approximation_distance_bound (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => zmod_polynomial_update (-2) (B o) α)
    (h_analytic_at_2 (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 h_scaled_bound_8 subgroup_index_finite mem_map_witness
  have M2 := main_approximation_distance_bound (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => zmod_tuple_reverse_index (B o) α) x_le_shift (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 h_scaled_bound_8 subgroup_index_finite mem_map_witness
  have h_approx_cond_14 : ((Fintype.card (is_norm_on_R2 κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have one_le_pow_eighteen : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (is_norm_on_R2 κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) h_e2_nonneg he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_sum_bound_3 := combined_expression_power_bound hT he0.le h_e2_nonneg hN2 hm0 h_applied_8 transition_matrix_existence (inverse_power_decay_modular_polynomial_evaluation_bounds hT)
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω M0 gram_determinant_properties) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := filter_approximation_with_sign (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) h_tau_bound_4 h0 E hE
    exact ⟨h.1.trans h_sum_bound_3, h.2⟩
  · have h := filter_approximation_with_sign (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) h_tau_bound_4 h1 E hE
    exact ⟨h.1.trans h_sum_bound_3, h.2⟩
  · have h := filter_approximation_no_sign (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans h_sum_bound_3, h.2⟩

end spectral_character_approximation.Filter.filter_approximation_existence
