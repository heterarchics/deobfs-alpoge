import Proofs.prime_existence_bounds
import Proofs.height_integer_embedding
import Proofs.witt_vector_step_bounds
import Proofs.witt_vector_submodule_2
import Proofs.mapped_submodule_assembly
import Proofs.entropy_distance_monotone
import Proofs.witt_vector_vanishing
import Proofs.tower_exponent_height
import Proofs.parameterized_bound_min
import Proofs.submodule_codim_bounds
import Proofs.graded_module_eval_bounds
import Proofs.weight_height_monotonicity
import Proofs.witt_vector_eval_divisibility_2
import Proofs.house_evaluation_log_bound
import Proofs.frobenius_witt_compat
import Proofs.bounded_covering_transcendence
import Proofs.combinatorial_size_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality height_bound_monomial_system

private theorem finite_place_value_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ cone_height x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem total_degree_le_under_ring_map {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem flat_bound_application (flat : divisibility_ideal_closure_properties) {n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : single_type_ramsey_bound (tower_exponent_bound_main_estimates_and_descent n) n (5 * a ^ 2) (B (5 * a ^ 2))) :
    Flat.flat_bound_property (tower_exponent_bound_main_estimates_and_descent n) n a (aux_bound_F n B a) := by
  intro F _ _ ι κ _ _ s k J h_partition h_param_6 hsa hak left_kernel_of_one_minus_eps pl w g τ γ M hF hτ' intertwining_structured_decomposition_partition_3 omega1_relation h_main_3
  have complexification_tensor_lift : 1 ≤ (1 + Real.log (Module.finrank ℚ F)) ^ tower_exponent_bound_main_estimates_and_descent n :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hF0 : 0 ≤ m3_bound_coefficient n F := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)))
  letI := adelic_transcendence_setup.mk_size_bound_instance a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : tree_data_validity ι κ Unit n s k := adelic_transcendence_setup.main_combinatorial_bound_diophantine_complexity_bounds h_partition h_param_6 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) (scaled_recursive_bound (Fintype.card ι) n (ceil_ratio_k k s)))
  have card : Fintype.card (diagram_energy_bounds ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_partition]
  have hι := h_partition.trans hak
  have hκ := h_param_6.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have from_membership : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using from_membership
  obtain ⟨hk, hwf⟩ := sz_bound_and_solution_property_transcendence_size_parameter ι κ Unit n s k hι hκ hU hn hnk hL
  have h_size_ge_one : 1 ≤ has_nat_size.sz k := le_trans from_membership hk.le
  have cq_ne_zero : ((aux_bound_F n B a k : ℕ) : ℝ) ≤ J := (le_mul_of_one_le_right (Nat.cast_nonneg _) complexification_tensor_lift).trans left_kernel_of_one_minus_eps
  have h_pos_2 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < aux_bound_F n B a k from Nat.mul_pos (Nat.succ_pos _) h_size_ge_one)) cq_ne_zero
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨nonneg_of_mul_nonneg_left (hF0.trans (hτ' l).1) h_pos_2, (hτ' l).2⟩
  obtain ⟨x, hA, hG, -⟩ := assignment_existence_result ι Unit s k hι hU from_membership hs (fun j _ => g j) τ γ (fun j _ => cone_height (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, div_nonneg (finite_place_value_nonneg _) h_pos_2.le, by rw [div_le_iff₀ h_pos_2]; linarith [(intertwining_structured_decomposition_partition_3 j hj).2.2.1]⟩,
      (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, by simpa using (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2⟩)
  have b_le_g_sub_u : B (5 * a ^ 2) (has_nat_size.sz k) ≤ aux_bound_F n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one)
  have j_squared_eq_neg_one : step_three (tower_exponent_bound_main_estimates_and_descent n) (B (5 * a ^ 2) (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k) F ≤ J := threshold_bound_le_iff.2
    ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.2 b_le_g_sub_u) (zero_le_one.trans complexification_tensor_lift)).trans left_kernel_of_one_minus_eps, by linarith⟩
  have hM' : cone_height M ≤ ((main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k : ℝ) * J :=
    h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  obtain ⟨q, hq, h_extra_75, cubic_diophantine_bound_for_helper_fn⟩ := hM F _ J (hwf x) (over_result_main ι κ n s k x) (tau_upper_bound_trivial ι κ Unit n s k x from_membership) rfl card j_squared_eq_neg_one M omega1_relation hM'
  refine ⟨q, hq, h_extra_75, ?_⟩
  intro y e ρ₀ h_y_decomp h_q_pow_le_rho h_representation
  obtain ⟨ρ, h_rho_4⟩ : ∃ ρ : κ → MvPolynomial ι (𝓞 F), ∀ i, ρ i = MvPolynomial.map (Int.castRingHom _) (ρ₀ i) := ⟨_, fun _ => rfl⟩
  have hρ : ∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k (aux_bound_F n B a k) J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0 := fun i => by
    rw [h_rho_4]
    refine ⟨⟨(total_degree_le_under_ring_map _ _).trans (h_q_pow_le_rho i).1.1, fun c => ?_⟩, (aeval_map_algebraMap (𝓞 F) _ _).trans (h_q_pow_le_rho i).2⟩
    rw [coeff_map, eq_intCast, height_integer_embedding.height_int_eq_abs]
    exact (h_q_pow_le_rho i).1.2 c
  obtain ⟨p, hp, σ, N, hpq, h_fixes_mem, hkp, transition_bound, h_scaled_bound_6, term_qfjbfg⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (over_number_field_main_proof flat evaluation_log_bound_assertion F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (has_nat_size.sz k)) J pl w g τ γ M q y e ρ x cq_ne_zero hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1⟩) (fun l => (h_y_decomp l).2) (fun i => (hρ i).1) h_representation hA
      (by linarith) (fun l => ⟨(hτ' l).1, (h_y_decomp l).1⟩) fun i => ⟨_, h_rho_4 i⟩)
  refine ⟨p, hp, σ, hpq, h_fixes_mem, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, bounded_integral_power_and_root⟩ := frobenius_witt_vector_compatibility F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  have preserved_under_ring_hom_algebraic_dependence_degree_transfer : (fun i => MvPolynomial.map (Int.castRingHom (witt_vector_over_Zp p)) (ρ₀ i)) = fun c => MvPolynomial.map σ (ρ c) :=
    funext fun c => by rw [h_rho_4, map_map, RingHom.ext_int (σ.comp _) (Int.castRingHom _)]
  rw [preserved_under_ring_hom_algebraic_dependence_degree_transfer]
  exact over_conclusion_main_result dual_annihilator_axioms_holds rank_ratio_bound_holds comap_submodule_monotone_in_data bound_as_min_of_two
    (main_proposition_assembly comap_submodule_monotone_in_data product_in_ideal_class_holds witt_vector_main_result_witt_vector_submodule_bounds main_result_203 main_result_under_val_condition over_some_property) main_result_number_field_main_result ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => cone_height (truncated_oval_component (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => cone_height (w i) / J)
    (fun c => ⟨(total_degree_le_under_ring_map σ (ρ c)).trans (hρ c).1.1, bounded_integral_power_and_root c⟩) hkp transition_bound h_scaled_bound_6
    (fun i => by show cone_height (y (pl i)) / J = cone_height (w i) / J; rw [h_representation i i.2]) hG (term_qfjbfg _ hrep) hA

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
