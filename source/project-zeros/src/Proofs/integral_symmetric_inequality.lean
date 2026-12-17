module

public import Proofs.valuation_truncation_identities

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

theorem normalized_gap_bounds {tag_of : ℝ≥0} (h_pos_zero_two : 0 < tag_of) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (h_mem_set_2 : U ⊆ Set.Ioc b (tag_of : ℝ)) (subset_ioc : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / tag_of) = e ∧ 0 < residual_half_max (μ / tag_of)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (coroot_commutes_with_other_e : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P ceiling_of_N : ℝ) (h_n_inl : 0 ≤ ceiling_of_N) :
    (tag_of : ℝ) * P * (∫ μ in U, 1 / μ) + ceiling_of_N * tag_of * (∫ μ in U, residual_half_max (μ / tag_of) / μ) ≤
      (∑ v, ((P + ceiling_of_N) / 2 * (∫ μ in U, (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - ceiling_of_N) / 2 * (∫ μ in U, (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (ceiling_of_N * (∫ μ in U, μ / μ)) := by
  classical
  have l_pos : (0 : ℝ) < tag_of := by exact_mod_cast h_pos_zero_two
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ v, 0 ≤ complement_weight v := fun v => by fin_cases v <;> norm_num [complement_weight, A]
  have h_index_sum_eq_two : ∑ v, complement_weight v = 2 := by norm_num [complement_weight, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (h_mem_set_2 hμ).1
  have hUI : U ⊆ Set.Icc b (tag_of : ℝ) := fun μ hμ => ⟨(h_mem_set_2 hμ).1.le, (h_mem_set_2 hμ).2⟩
  have kernel_nonzero_2 : ∀ x ∈ Set.Icc b (tag_of : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (tag_of : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [indicator_min_truncation, Set.indicator_of_mem (subset_ioc hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (implies_hecke_eigenvec_and_sl2_triple_3 v), Real.coe_toNNReal _ hk]
  have h_prod_bound : ∀ v, Set.EqOn (fun μ => (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [indicator_complement_truncation, Set.indicator_of_mem (subset_ioc hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (implies_hecke_eigenvec_and_sl2_triple_3 v), Real.coe_toNNReal _ hk]
  have h_valuation_bound_6 : Set.EqOn (fun μ => residual_half_max (μ / tag_of) / μ)
      (fun μ => (μ - ∑ v, |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ|) / tag_of / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (tag_of : ℝ) * (μ / tag_of) = μ := by field_simp
    have hx : μ / tag_of - ∑ v, |complement_weight v - (e v : ℝ) * (μ / tag_of)| = (μ - ∑ v, |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ|) / tag_of := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ = tag_of * (complement_weight v - (e v : ℝ) * (μ / tag_of)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos l_pos, eq_div_iff l_pos.ne']
      ring
    have ht : 0 < μ / tag_of - ∑ v, |complement_weight v - (e v : ℝ) * (μ / tag_of)| := by
      unfold residual_half_max at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show residual_half_max (μ / tag_of) / μ = (μ - ∑ v, |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ|) / tag_of / 2 / μ
    unfold residual_half_max
    rw [h1, max_eq_right ht.le, hx]
  have existence_special_eigenvector : ∀ μ ∈ U, μ - ∑ v, |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) - max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ| ≤
        min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) - max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast coroot_commutes_with_other_e v) hμ0.le
      rcases le_total ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = tag_of * complement_weight v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_prod_bound v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) + max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0 = tag_of * complement_weight v := by
        rcases le_total ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) / μ + max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0 / μ = tag_of * complement_weight v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact kernel_nonzero_2))
    · exact hint _ (by fun_prop (disch := exact kernel_nonzero_2))
  have h_a_exists : ∑ v, ((∫ μ in U, (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * tag_of * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, h_index_sum_eq_two]
    ring
  have boolean_component_weight : ∀ v, (∫ μ in U, (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) / μ - max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_prod_bound v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact kernel_nonzero_2))) (hint _ (by fun_prop (disch := exact kernel_nonzero_2)))).symm
  have hR : ∑ v, ((∫ μ in U, (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) - max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => boolean_component_weight v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) / μ - max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((tag_of : ℝ) * complement_weight v) ((e' v : ℝ) * μ) - max ((tag_of : ℝ) * complement_weight v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact kernel_nonzero_2))
  have hB : 2 * (tag_of : ℝ) * (∫ μ in U, residual_half_max (μ / tag_of) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU h_valuation_bound_6, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact kernel_nonzero_2))) (hint _ (by fun_prop (disch := exact kernel_nonzero_2))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have h_map_ne_zero_2 : μ ≠ 0 := hμ0.ne'
      have l_nonzero_on_ball : (tag_of : ℝ) ≠ 0 := l_pos.ne'
      have heq : 2 * (tag_of : ℝ) * ((μ - ∑ v, |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ|) / tag_of / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(tag_of : ℝ) * complement_weight v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (existence_special_eigenvector μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact kernel_nonzero_2))
    · exact hint _ (by fun_prop (disch := exact kernel_nonzero_2))
  have alg : ∀ (full_sum_bounds_and_degree_inequality combined_index_type_admissible_pair_data_bundle has_nontrivial_orbit : ℝ) (integral_closure_subring_valuation_subring_equivalence_2 extended_ideal_taylor_shift_ideal_variety : Fin 3 → ℝ), ∑ v, (integral_closure_subring_valuation_subring_equivalence_2 v + extended_ideal_taylor_shift_ideal_variety v) = 2 * tag_of * full_sum_bounds_and_degree_inequality →
      2 * (tag_of : ℝ) * has_nontrivial_orbit + 2 * (δ : ℝ) * combined_index_type_admissible_pair_data_bundle ≤ ∑ v, (integral_closure_subring_valuation_subring_equivalence_2 v - extended_ideal_taylor_shift_ideal_variety v) →
      (tag_of : ℝ) * P * full_sum_bounds_and_degree_inequality + ceiling_of_N * tag_of * has_nontrivial_orbit ≤
        (∑ v, ((P + ceiling_of_N) / 2 * integral_closure_subring_valuation_subring_equivalence_2 v + (P - ceiling_of_N) / 2 * extended_ideal_taylor_shift_ideal_variety v)) - δ * (ceiling_of_N * combined_index_type_admissible_pair_data_bundle) := by
    intro full_sum_bounds_and_degree_inequality combined_index_type_admissible_pair_data_bundle has_nontrivial_orbit integral_closure_subring_valuation_subring_equivalence_2 extended_ideal_taylor_shift_ideal_variety h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_n_inl
    have h4 : P * ∑ v, (integral_closure_subring_valuation_subring_equivalence_2 v + extended_ideal_taylor_shift_ideal_variety v) = P * (2 * tag_of * full_sum_bounds_and_degree_inequality) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ h_a_exists hB


end spectral_character_approximation.Filter.cone_sequence_polynomial_identities
