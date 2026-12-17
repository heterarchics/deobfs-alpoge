import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem product_norm_inequality_main_approximation_theorem (s : Multiset ℂ) (T c : ℂ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ z ∈ s, k * ‖c - z‖ ≤ ‖T - z‖) :
    k ^ Multiset.card s * ‖(s.map fun z => c - z).prod‖ ≤ ‖(s.map fun z => T - z).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
    calc k ^ Multiset.card s * k * (‖c - a‖ * ‖(s.map fun z => c - z).prod‖)
        = (k * ‖c - a‖) * (k ^ Multiset.card s * ‖(s.map fun z => c - z).prod‖) := by ring
      _ ≤ ‖T - a‖ * ‖(s.map fun z => T - z).prod‖ :=
        mul_le_mul ha hs (by positivity) (norm_nonneg _)

theorem poly_eval_as_leading_coeff_times_root_product (p : ℂ[X]) (x : ℂ) :
    p.eval x = p.leadingCoeff * (p.roots.map fun z => x - z).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  simp [eval_multiset_prod, Multiset.map_map]

theorem half_delta_norm_inequality (c z T : ℂ) (δ ρ : ℝ) (h_delta_nonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hT : dist T c < ρ) (hz : ¬ dist T z < δ * ρ) : δ / 2 * ‖c - z‖ ≤ ‖T - z‖ := by
  rw [dist_eq_norm] at hT hz
  rw [not_lt] at hz
  have h1 : ‖c - z‖ ≤ ‖T - c‖ + ‖T - z‖ := by
    calc ‖c - z‖ = ‖(T - z) - (T - c)‖ := by ring_nf
      _ ≤ ‖T - z‖ + ‖T - c‖ := norm_sub_le _ _
      _ = ‖T - c‖ + ‖T - z‖ := add_comm _ _
  by_cases h2 : ‖c - z‖ ≤ 2 * ρ
  · nlinarith
  · rw [not_le] at h2
    nlinarith [norm_nonneg (c - z)]

theorem polynomial_integral_lower_bound_holds : polynomial_integral_lower_bound_alias := by
  intro N α hα
  set δ : ℝ := 1 / ((N : ℝ) + 1) with h_det_eq_8
  have h_delta_nonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_det_eq_8, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_power_bound_2 : (N : ℝ) * δ ^ 2 ≤ 1 / 4 := by
    rw [h_det_eq_8, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  set k : ℝ := δ / 2 with k_def
  have transition_matrix_existence : 0 ≤ k := by positivity
  have from_membership : k ≤ 1 := by rw [k_def]; linarith
  refine ⟨Real.pi / 2 * (k ^ N) ^ α, by positivity, ?_⟩
  intro p c ρ hN hρ
  set U : Set ℂ := ⋃ z ∈ p.roots.toFinset, Metric.ball z (δ * ρ) with hU
  set S : Set ℂ := Metric.ball c ρ \ U with h_s_def_3
  have hS : MeasurableSet S :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
  have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hvol : ∀ (a : ℂ) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume (Metric.ball a r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    intro a r hr
    rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  have existence_special_eigenvector : ∀ T ∈ S, (k ^ N) ^ α * ‖p.eval c‖ ^ α ≤ ‖p.eval T‖ ^ α := by
    intro T hT
    rw [h_s_def_3, Set.mem_sdiff, hU] at hT
    obtain ⟨h_continuous_4, hTU⟩ := hT
    simp only [Set.mem_iUnion, Multiset.mem_toFinset, not_exists] at hTU
    have h_integrable_9 : ∀ z ∈ p.roots, k * ‖c - z‖ ≤ ‖T - z‖ := fun z hz =>
      half_delta_norm_inequality c z T δ ρ h_delta_nonneg.le hδ1 (Metric.mem_ball.mp h_continuous_4)
        (fun h => hTU z hz (Metric.mem_ball.mpr h))
    have H_product_rule := product_norm_inequality_main_approximation_theorem p.roots T c k transition_matrix_existence h_integrable_9
    have hcard : Multiset.card p.roots ≤ N :=
      (IsAlgClosed.card_roots_eq_natDegree (p := p)).le.trans hN
    have transition_bound : k ^ N ≤ k ^ Multiset.card p.roots := pow_le_pow_of_le_one transition_matrix_existence from_membership hcard
    have log_bound_2 : k ^ N * ‖p.eval c‖ ≤ ‖p.eval T‖ := by
      rw [poly_eval_as_leading_coeff_times_root_product p c, poly_eval_as_leading_coeff_times_root_product p T, norm_mul, norm_mul]
      calc k ^ N * (‖p.leadingCoeff‖ * ‖(p.roots.map fun z => c - z).prod‖)
          ≤ k ^ Multiset.card p.roots *
              (‖p.leadingCoeff‖ * ‖(p.roots.map fun z => c - z).prod‖) :=
            mul_le_mul_of_nonneg_right transition_bound (by positivity)
        _ = ‖p.leadingCoeff‖ *
              (k ^ Multiset.card p.roots * ‖(p.roots.map fun z => c - z).prod‖) := by ring
        _ ≤ ‖p.leadingCoeff‖ * ‖(p.roots.map fun z => T - z).prod‖ :=
            mul_le_mul_of_nonneg_left H_product_rule (norm_nonneg _)
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) log_bound_2 hα
  have hu_prop : MeasureTheory.volume U ≤ ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
    have hc : (p.roots.toFinset.card : ℝ) ≤ N := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans
        ((IsAlgClosed.card_roots_eq_natDegree (p := p)).le.trans hN)
    calc MeasureTheory.volume U
        ≤ ∑ z ∈ p.roots.toFinset, MeasureTheory.volume (Metric.ball z (δ * ρ)) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ z ∈ p.roots.toFinset, ENNReal.ofReal ((δ * ρ) ^ 2 * Real.pi) :=
          Finset.sum_congr rfl fun z _ => hvol z _ (by positivity)
      _ = ENNReal.ofReal (p.roots.toFinset.card * ((δ * ρ) ^ 2 * Real.pi)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
          apply ENNReal.ofReal_le_ofReal
          have valuation_condition : 0 ≤ ρ ^ 2 * Real.pi := by positivity
          calc (p.roots.toFinset.card : ℝ) * ((δ * ρ) ^ 2 * Real.pi)
              = (p.roots.toFinset.card * δ ^ 2) * (ρ ^ 2 * Real.pi) := by ring
            _ ≤ (N * δ ^ 2) * (ρ ^ 2 * Real.pi) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) valuation_condition
            _ ≤ 1 / 4 * (ρ ^ 2 * Real.pi) := mul_le_mul_of_nonneg_right h_power_bound_2 valuation_condition
            _ = ρ ^ 2 * Real.pi / 4 := by ring
  have h_span_eq_germ_submodule : ENNReal.ofReal (Real.pi * ρ ^ 2 / 2) ≤ MeasureTheory.volume S := by
    have hsub : Metric.ball c ρ ⊆ S ∪ U := by
      intro T hT
      by_cases h : T ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hT, h⟩
    have h1 : ENNReal.ofReal (ρ ^ 2 * Real.pi) ≤
        MeasureTheory.volume S + ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
      rw [← hvol c ρ hρ.le]
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl hu_prop))
    have h2 := tsub_le_iff_right.mpr h1
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
    nlinarith [Real.pi_pos, sq_nonneg ρ]
  calc ENNReal.ofReal (Real.pi / 2 * (k ^ N) ^ α * ‖p.eval c‖ ^ α * ρ ^ 2)
      = ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) *
          ENNReal.ofReal (Real.pi * ρ ^ 2 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) * MeasureTheory.volume S := by gcongr
    _ = ∫⁻ _ in S, ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) :=
        (MeasureTheory.setLIntegral_const _ _).symm
    _ ≤ ∫⁻ T in S, ENNReal.ofReal (‖p.eval T‖ ^ α) :=
        MeasureTheory.setLIntegral_mono' hS fun T hT => ENNReal.ofReal_le_ofReal (existence_special_eigenvector T hT)
    _ ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α) :=
        MeasureTheory.lintegral_mono_set Set.sdiff_subset

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
