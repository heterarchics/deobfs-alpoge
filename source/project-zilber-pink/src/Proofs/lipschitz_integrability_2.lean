module

public import Proofs.sieve_density_power_bound
public import Proofs.smoothed_counting_inequality
public import Proofs.lipschitz_exponential_decay
public import Proofs.lipschitz_exponential_convergence
public import Proofs.laplace_prime_integral
public import Proofs.exponential_convergence_rate
public import Proofs.laplace_transform_analytic_2

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem lipschitz_on_additive_combinatorics_sieve_2 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (third_order_smoothed_derivative a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := lipschitz_on_with_bounded_coefficients ha ha' hα hα'
  exact integral_transform_lipschitz_preservation (fun k => by fin_cases k <;> norm_num) hL

theorem lipschitz_on_additive_combinatorics_sieve_3 :
    ∃ L : NNReal, LipschitzOnWith L specific_real_function_via_integral_transform (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := lipschitz_on_nonneg_reals
  exact integral_transform_lipschitz_preservation (fun k => by fin_cases k <;> norm_num) hL

theorem integrability_by_domination {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

theorem integrability_of_shifted_exponential {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_approx_cond_3 : valid_smoothing_weights sh) {𝒬 : Set ℕ} (valuation_matrix : set_has_positive_density_lower_bound 𝒬) {δ : ℝ} (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1 / 2)
    (h : sieve_inequality_with_arbitrary_subset sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |third_order_smoothed_derivative (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => third_order_smoothed_derivative (sh c) (1 / Fintype.card Γ) with h_s_def_3
  set E := third_order_smoothed_derivative (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose finite_rel_sublattice h_finrank_le_s using fun c => lipschitz_on_additive_combinatorics_sieve_2 (h_approx_cond_3.1 c) (h_approx_cond_3.entry_le_one c) hα hα'
  obtain ⟨germ_data_structure, cardinality_bound_9⟩ := lipschitz_on_additive_combinatorics_sieve_3
  have h_param_ineq_2 := sieve_density_conclusion h_approx_cond_3 valuation_matrix hδ h_delta_prime_bound h
  obtain ⟨h_prime, ell_i0_ne_zero⟩ := zeta_log_derivative_limit_integrability hδ h_delta_prime_bound h_param_ineq_2
  obtain ⟨C₀, hC₀⟩ := lipschitz_exponential_decay_bound cardinality_bound_9 (by linarith : (0 : ℝ) ≤ δ / 2)
    (ell_i0_ne_zero (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := exists_limit_with_exp_decay_bound (fun p => (h_approx_cond_3.prime_defect_in_unit_interval p).1)
    (fun p => (h_approx_cond_3.prime_defect_in_unit_interval p).2) h_approx_cond_3.prime_defect_finite_support
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = specific_real_function_via_integral_transform t - E t := fun t ht => by
    rw [decomposition_formula_additive_combinatorics_sieve h_approx_cond_3 ht]
    ring
  have h_forall_t_bound : ∀ t, 1 ≤ t →
      |∑ c, S c t - (h_prime - m)| ≤ |specific_real_function_via_integral_transform t - h_prime| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |specific_real_function_via_integral_transform t - E t - (h_prime - m)| = |(specific_real_function_via_integral_transform t - h_prime) - (E t - m)| := by
          ring_nf
      _ ≤ |specific_real_function_via_integral_transform t - h_prime| + |E t - m| := abs_sub _ _
      _ ≤ |specific_real_function_via_integral_transform t - h_prime| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (h_prime - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (h_forall_t_bound t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := laplace_transform_analyticity.t_exp_decay_bound (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, bound_monotone_exponent⟩ := sieve_inequality_with_arbitrary_subset.smoothed_counting_inequality h_approx_cond_3 (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := bound_monotone_exponent B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht main_hypothesis_bundle_instance q hq h_coeff_bounded h_choose_property
    have h_log_inverse_eq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h_upper_bound_10 := fun c' => ht q hq h_coeff_bounded h_choose_property c'
    have h_frobenius_defect_eq : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h_sum_split : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have analytic_approx_3 := abs_le.1 (hC₂ t main_hypothesis_bundle_instance)
    have iterated_tower_bounds_3 := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have h_card_bound_21 := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (h_prime - m)) - (∑ c', S c' t - (h_prime - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have h_prod_bound : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (h_upper_bound_10 c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left h_sum_split (abs_nonneg _))
    have l_fixes_vector_c : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left h_frobenius_defect_eq (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have bracket_mul_vec_commute_phi : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left h_frobenius_defect_eq (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := h_upper_bound_10 c
    rw [abs_le]
    constructor
    · nlinarith [h_card_bound_21, hsum, h_prod_bound, f1, f2, l_fixes_vector_c, analytic_approx_3, iterated_tower_bounds_3]
    · nlinarith [hc', bracket_mul_vec_commute_phi, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := lipschitz_converges_exponentially (h_finrank_le_s c) valuation_matrix (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have diag_conjugator_low_eigenvalue : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := valuation_matrix.dense_set_power_bound (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := bound_monotone_exponent B
    refine exponential_convergence_rate (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t h_teichmuller_zero h_trdeg_bound_3 main_hypothesis_bundle_instance
    obtain ⟨q, hq, h_coeff_bounded, h_choose_property⟩ := h_teichmuller_zero
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at h_coeff_bounded
    rw [eB] at h_choose_property
    refine ⟨t + Real.log q, ?_, h_trdeg_bound_3 q hq h_coeff_bounded h_choose_property c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using diag_conjugator_low_eigenvalue
  have h_tendsto_zero : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have h_cont : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have h_sum_tendsto : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (h_prime - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ h_cont
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have h_le_smul_symm : ∑ c, ℓ c = h_prime - m := tendsto_nhds_unique h_tendsto_zero h_sum_tendsto
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set data_bundle_almost_complex_lattice_automorphic := ∑ c, |D c| with h_diff_det
  have h_di_zero : 0 ≤ data_bundle_almost_complex_lattice_automorphic := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |specific_real_function_via_integral_transform t - h_prime| + |C₁| * (t * rexp (-t)) + data_bundle_almost_complex_lattice_automorphic * rexp (-δ * t) := by
    intro t ht
    have main_hypothesis_bundle_instance : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have val_eq_one_3 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have hdc_2 := ht₁ t main_hypothesis_bundle_instance
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ data_bundle_almost_complex_lattice_automorphic * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have h_card_bound_21 := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (h_prime - m) := by
      rw [Finset.sum_sub_distrib, h_le_smul_symm]
    have h_prod_bound : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ data_bundle_almost_complex_lattice_automorphic * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [hdc_2 c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = data_bundle_almost_complex_lattice_automorphic * rexp (-δ * t) := by rw [h_diff_det, Finset.sum_mul]
    have last_component_6 := abs_le.1 ((h_forall_t_bound t val_eq_one_3).trans le_rfl)
    have hk := abs_nonneg (specific_real_function_via_integral_transform t - h_prime)
    have spectrum_map_comp_3 : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [hdc_2 c, hab c, hle]
    · linarith [last_component_6.2, h_prod_bound, h_card_bound_21, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((h_finrank_le_s c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |specific_real_function_via_integral_transform t - h_prime| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + data_bundle_almost_complex_lattice_automorphic * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((ell_i0_ne_zero σ hσ).add ((integrable_t_times_exp_neg hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine integrability_by_domination hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|specific_real_function_via_integral_transform t - h_prime| + |C₁| * (t * rexp (-t)) + data_bundle_almost_complex_lattice_automorphic * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc data_bundle_almost_complex_lattice_automorphic, e2]

end additive_combinatorics_sieve
