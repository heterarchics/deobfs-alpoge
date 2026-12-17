import Proofs.matrix_gramian_commutator

open Filter Topology Metric

namespace derivation_frame_existence.spectral_sl2_analytic

theorem subharmonic_axioms_imply_global_bound : subharmonic_axioms → subharmonic_global_bound := by
  intro ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ Ψ t₀ R c c0 co coeff_map_sum t m
  rw [mem_ball_iff_norm] at m
  have a0 := norm_nonneg (t - t₀)
  have sq : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < (b ^ 2 - a ^ 2) ^ 2 := fun h l => pow_pos (sub_pos.2 (pow_lt_pow_left₀ l h two_ne_zero)) 2
  rw [le_div_iff₀ (sq a0 m)]
  rcases le_or_gt (Ψ t) 0 with z | z
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le z) (sq_nonneg _)).trans (by positivity)
  have bound_card_product_function_space : Continuous fun ρ : ℝ => c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 := by fun_prop
  refine le_of_tendsto ((bound_card_product_function_space.tendsto R).mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) (mem_of_superset (Ioo_mem_nhdsLT m) fun ρ ⟨l, u⟩ => ?_)
  have card_fin_func_bound : Continuous fun s : ℂ => (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := by fun_prop
  have tm : t ∈ closedBall t₀ ρ := mem_closedBall_iff_norm.2 l.le
  obtain ⟨s, sum_is_type_fn, max_valuation⟩ := (isCompact_closedBall t₀ ρ).exists_isMaxOn (f := fun s => Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) ⟨t, tm⟩
    ((co.mono (closedBall_subset_ball u)).mul card_fin_func_bound.continuousOn)
  have le : Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := max_valuation tm
  have substitution_hom := (mul_pos z (sq a0 l)).trans_le le
  have lt : ‖s - t₀‖ < ρ := (mem_closedBall_iff_norm.1 sum_is_type_fn).lt_of_ne fun e => by
    rw [e, sub_self, zero_pow two_ne_zero, mul_zero] at substitution_hom
    exact substitution_hom.false
  have w := sq (norm_nonneg _) lt
  have k := s2 _ s _ (s1 _ _ s _ _ (coeff_map_sum s (closedBall_subset_ball u sum_is_type_fn) ((mul_pos_iff_of_pos_right w).1 substitution_hom)) (main_theorem_chain_2_main_implication_chains t₀ s ρ lt))
    (max_valuation.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.2 lt)))
  have k' := (le_div_iff₀ w).1 (sub_nonpos.1 ((sub_eq_add_neg _ _).trans_le k))
  have r2 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (a0.trans l.le) u.le 2
  have := mul_le_mul_of_nonneg_left le c0.le
  change c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ 2 * R ^ 2
  linarith

end derivation_frame_existence.spectral_sl2_analytic
