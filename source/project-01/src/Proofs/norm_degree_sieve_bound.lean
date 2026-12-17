import Proofs.growth_approximation
import Proofs.empty_module_24
import Proofs.tower_exponent_height_bounds
import Proofs.bounded_covering_transcendence
import Proofs.combinatorial_size_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.algebraic_number_theory_minkowski.paired_orthogonality number_field_data

private theorem norm_nonneg_number_field_main_result {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ mean_log_abs_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem map_totalDegree_le_number_field_main_result {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem browning_sieve_bound_conclusion {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a) (hM : single_type_ramsey_bound e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    parametric_property_implication (fun F _ _ ι κ _ _ => exceptional_prime_exclusion_property F ι κ) e₀ n a (aux_bound_F n B a) := by
  intro F _ _ ι κ _ _ s k J h_partition h_param_7 hsa hak left_kernel_of_one_minus_eps pl w g τ γ M hτ intertwining_structured_decomposition_partition_3 omega1_relation h_main_4
  letI := adelic_transcendence_setup.mk_size_bound_instance a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : good_state_structure ι κ Unit n s k := adelic_transcendence_setup.main_combinatorial_bound_diophantine_complexity_bounds h_partition h_param_7 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) (scaled_recursive_bound (Fintype.card ι) n (ceil_ratio_k k s)))
  have card : Fintype.card (compatible_norm_map_structure ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_partition]
  have hι := h_partition.trans hak
  have hκ := h_param_7.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have from_membership : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using from_membership
  obtain ⟨hk, hwf⟩ := sz_bound_and_solution_property_transcendence_size_parameter ι κ Unit n s k hι hκ hU hn hnk hL
  have h_size_ge_one : 1 ≤ size_bound_class.sz k := le_trans from_membership hk.le
  have cq_ne_zero : ((aux_bound_F n B a k : ℕ) : ℝ) ≤ J := le_trans ((error_term_basic_properties e₀ F).2.2.1 _) left_kernel_of_one_minus_eps
  have h_pos_2 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < aux_bound_F n B a k from Nat.mul_pos (Nat.succ_pos _) h_size_ge_one)) cq_ne_zero
  obtain ⟨x, hA, hG, -⟩ := assignment_existence_result ι Unit s k hι hU from_membership hs (fun j _ => g j) τ γ (fun j _ => mean_log_abs_norm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, div_nonneg (norm_nonneg_number_field_main_result _) h_pos_2.le, by rw [div_le_iff₀ h_pos_2]; linarith [(intertwining_structured_decomposition_partition_3 j hj).2.2.1]⟩,
      (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, by simpa using (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2⟩)
  have b_le_g_sub_u : B (5 * a ^ 2) (size_bound_class.sz k) ≤ aux_bound_F n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one)
  have j_squared_eq_neg_one : step_three e₀ (B (5 * a ^ 2) (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k) F ≤ J := le_trans ((error_term_basic_properties e₀ F).2.1 _ _ b_le_g_sub_u) left_kernel_of_one_minus_eps
  have hM' : mean_log_abs_norm M ≤ ((main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k : ℝ) * J :=
    h_main_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  obtain ⟨q, hq, h_extra_60, cubic_diophantine_bound_for_helper_fn⟩ := hM F _ J (hwf x) (over_result_main ι κ n s k x) (tau_upper_bound_trivial ι κ Unit n s k x from_membership) rfl card j_squared_eq_neg_one M omega1_relation hM'
  refine ⟨q, hq, h_extra_60, ?_⟩
  intro y e ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, σ, N, hpq, h_fixes_mem, hkp, transition_bound, h_scaled_bound_6, term_grabup⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (height_properties_bundle_implies evaluation_log_bound_assertion F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (size_bound_class.sz k)) J pl w g τ γ M q y e ρ x cq_ne_zero hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1⟩) h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, σ, hpq, h_fixes_mem, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, bounded_integral_power_and_root⟩ := frobenius_witt_vector_compatibility F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact over_conclusion_holds dual_annihilator_axioms_holds rank_ratio_bound_holds comap_submodule_monotone_in_data bound_as_min_of_two
    (trivial_self_reference comap_submodule_monotone_in_data product_in_ideal_class_holds witt_vector_main_result_witt_vector_submodule_bounds main_result_133 main_result_under_val_condition over_some_property) main_bound_statement_holds ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => mean_log_abs_norm (truncated_oval_component (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => mean_log_abs_norm (w i) / J)
    (fun c => ⟨(map_totalDegree_le_number_field_main_result σ (ρ c)).trans (hρ c).1.1, bounded_integral_power_and_root c⟩) hkp transition_bound h_scaled_bound_6
    (fun i => by show mean_log_abs_norm (y (pl i)) / J = mean_log_abs_norm (w i) / J; rw [h_representation i i.2]) hG (term_grabup _ hrep) hA

end bounded_height_framework_2.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
