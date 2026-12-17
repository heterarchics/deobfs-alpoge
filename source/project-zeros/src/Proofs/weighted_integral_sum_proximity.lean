module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.tower_map_additivity
public import Proofs.independence_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.weighted_integral_sum_proximity

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem sixty_times_sqrt_eT_bound (hT : sieve_condition sc) : 60 * √(sc.e * sc.T) ≤ sieve_decay_power sc 1 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_bound_3600 : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have house_pow_le_pow_house : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt valuation_subring_integral)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt valuation_subring_integral)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt valuation_subring_integral) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (h_bound_3600.trans house_pow_le_pow_house) hpos
  have h_div_le_self : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt valuation_subring_integral)]; norm_num
  unfold sieve_decay_power
  rw [h_div_le_self, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem product_formula_approximation_error {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.field_sieve_data sc (Q α) (a α)) (J' : ∀ α, w.field_sieve_data sc (Q α) (b α)) {X : product_finite_type → ∀ α, ZMod (Q α)}
    (hX : uniform_random_variable X) :
    |inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) -
                        ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have h_analytic_at_2 := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (h_analytic_at_2.1 α), (J α).mean _ (h_analytic_at_2.1 α)⟩
  have double_poly_map : ∀ α, (J' α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_analytic_at_2.1 α), (J' α).mean _ (h_analytic_at_2.1 α)⟩
  have hip : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) =
      ∑ α, inner_product_form ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    independence_norm_misc.prod_sum_2 h_analytic_at_2.2 m1 double_poly_map
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => main_construction_data_additive_combinatorics_sieve.field_sieve_data.cross_inner_product_approx (w := w) (J := J α) (J' := J' α)
    (hX := h_analytic_at_2.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem smul_scaling_weighted_integral_smul_bounds (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (c • a) (c • a) = (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve n a a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem integral_operator_scalar_right (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n a (c • a) = (c : ℝ) * weighted_integral_sum_additive_combinatorics_sieve n a a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem smul_pair_proximity {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.field_sieve_data sc (Q α) (p α))
    (J' : ∀ α, w.field_sieve_data sc (Q α) (c • p α)) :
    corner_distance_structure (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have hd_one_one := abs_le.1 (product_formula_approximation_error J J hX)
  have blocks_eq := abs_le.1 (product_formula_approximation_error J' J' hX)
  have h12 := abs_le.1 (product_formula_approximation_error J J' hX)
  simp only [smul_scaling_weighted_integral_smul_bounds, integral_operator_scalar_right, ← Finset.mul_sum] at blocks_eq h12
  set x := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X
  set z := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X
  set G := ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, mul_pow, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, inner_smul_left_nnreal]
    nlinarith [mul_le_mul_of_nonneg_left hd_one_one.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem integrable_f_g_over_mu {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg rational_in_zmultiples_implies_zero hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem integral_operator_additive_first_arg (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    weighted_integral_sum_additive_combinatorics_sieve n (a + b) c = weighted_integral_sum_additive_combinatorics_sieve n a c + weighted_integral_sum_additive_combinatorics_sieve n b c := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem symmetric_in_b (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : weighted_integral_sum_additive_combinatorics_sieve n a b = weighted_integral_sum_additive_combinatorics_sieve n b a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem integrable_product_from {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc Q a) (J' : w.field_sieve_data sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  integrable_f_g_over_mu (J.iterative_join.1 m) (J'.iterative_join.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem add_pair_proximity {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.field_sieve_data sc (Q α) (p α)) (J' : ∀ α, w.field_sieve_data sc (Q α) (p' α))
    (h_approx_field : ∀ α, w.field_sieve_data sc (Q α) ((p + p') α)) :
    corner_distance_structure (add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_approx_field α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have h_idempotent_9 := abs_le.1 (product_formula_approximation_error J J hX)
  have h_place_height := abs_le.1 (product_formula_approximation_error J' J' hX)
  have hab := abs_le.1 (product_formula_approximation_error J J' hX)
  have hss := abs_le.1 (product_formula_approximation_error h_approx_field h_approx_field hX)
  have hsa := abs_le.1 (product_formula_approximation_error h_approx_field J hX)
  have quadratic_form_bound_by_rank := abs_le.1 (product_formula_approximation_error h_approx_field J' hX)
  have e1 : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((p + p') α) ((p + p') α) =
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((p + p') α) (p α) + ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [symmetric_in_b, symmetric_in_b sc.n _ (p α), symmetric_in_b sc.n _ (p' α)]
    exact integral_operator_additive_first_arg sc.n (integrable_product_from (J α) (h_approx_field α)) (integrable_product_from (J' α) (h_approx_field α))
  have e2 : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((p + p') α) (p α) =
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) + ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [symmetric_in_b sc.n (p α) (p' α)]
    exact integral_operator_additive_first_arg sc.n (integrable_product_from (J α) (J α)) (integrable_product_from (J' α) (J α))
  have eval_rename_sum_inr_eq_aeval_map : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((p + p') α) (p' α) =
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p' α) + ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact integral_operator_additive_first_arg sc.n (integrable_product_from (J α) (J' α)) (integrable_product_from (J' α) (J' α))
  set x := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X
  set y := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X
  set z := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_approx_field α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have height_product_bound_height_invariance_and_dependence := additive_pairing z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, inner_symm_normed_cone_structure (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem shifted_product_proximity {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.field_sieve_data sc (Q α) (p α)) (J' : ∀ α, w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ))
    (h_k_g_snd : ∀ α, corner_distance_structure (scale_tower θ (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction E) :
    corner_distance_structure (scale_tower θ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have h_analytic_at_2 := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
  rw [product_distribution_commutes θ _ X hX]
  set u : σ → w.A.M.F := fun α => (scale_tower θ (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(scale_tower θ (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix _ (h_analytic_at_2.1 α), (scale_tower θ (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean _ (h_analytic_at_2.1 α)⟩
  have mv : ∀ α, v α ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_analytic_at_2.1 α), (J' α).mean _ (h_analytic_at_2.1 α)⟩
  have h_u_le_pow13 := independence_norm_misc.prod_sum_2 h_analytic_at_2.2 mu mu
  have h_mul_self_sqrt := independence_norm_misc.prod_sum_2 h_analytic_at_2.2 mv mv
  have huv := independence_norm_misc.prod_sum_2 h_analytic_at_2.2 mu mv
  have reindex_valuation : ∀ α, dist (u α) (v α) ≤ E := fun α => h_k_g_snd α _ (h_analytic_at_2.1 α)
  have hsum : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, h_u_le_pow13, h_mul_self_sqrt, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, inner_product_form (u α) (u α) + inner_product_form (v α) (v α) - 2 * inner_product_form (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm, ← dist_sq_expansion_normed_cone_structure]
      exact pow_le_pow_left₀ dist_nonneg (reindex_valuation α) 2
    calc ∑ α, inner_product_form (u α) (u α) + ∑ α, inner_product_form (v α) (v α) - 2 * ∑ α, inner_product_form (u α) (v α)
        = ∑ α, (inner_product_form (u α) (u α) + inner_product_form (v α) (v α) - 2 * inner_product_form (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem exists_divisor_with_log_bounds {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (h_lo_nonneg_2 : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {h_degree_bound_32 : ℕ} (h_nat_ge_one : 1 ≤ h_degree_bound_32) (hQa : Real.log h_degree_bound_32 ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (h_degree_bound_32 : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have field_descent_to_polynomial : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have l_pos : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) field_descent_to_polynomial)
  have house_pow_le_pow_house : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp h_lo_nonneg_2
  have integral_valued_implies_bounded_denominator : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have norm_inv_two_rat_le_one : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have zero_character_bounded_denominator : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans integral_valued_implies_bounded_denominator)
  have pos_power_term : 0 < q' := by exact_mod_cast zero_character_bounded_denominator
  have h_log_nonneg_26 : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) integral_valued_implies_bounded_denominator
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have h_log_two_nonneg : Real.log q' ≤ lo + 1 := by
    have h2_applied : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log zero_character_bounded_denominator this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (h_degree_bound_32 : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have h_continuous_3 : 0 < T ^ c₀ := pow_pos valuation_subring_integral _
  have cumulative_implication : 0 ≤ (h_degree_bound_32 : ℝ) * T ^ 4 := by positivity
  have h_poly_coeff_nonneg : 0 < A := by have := mul_pos zero_character_bounded_denominator h_continuous_3; linarith
  have from_membership : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have transfer_prop_a : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have h_q_plus_one_bound : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ zero_character_bounded_denominator] at from_membership; linarith
  have card_lower_bound_5 : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left transfer_prop_a zero_character_bounded_denominator
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt zero_character_bounded_denominator)] at this; linarith
  refine ⟨q', q' * k, pos_power_term, dvd_mul_right _ _, h_log_nonneg_26, h_log_two_nonneg, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos zero_character_bounded_denominator h_continuous_3; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le h_poly_coeff_nonneg h_q_plus_one_bound
    rw [Real.log_le_iff_le_exp hpos]
    have pos_2 : (0 : ℝ) < h_degree_bound_32 := by exact_mod_cast h_nat_ge_one
    have exp_upper_bound_6 : (h_degree_bound_32 : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log pos_2]; exact Real.exp_le_exp.2 hQa
    have choice_2_aI1_n1_le_k0_2T : (h_degree_bound_32 : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [house_pow_le_pow_house 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right exp_upper_bound_6 (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have choice_a_n1_bound : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [house_pow_le_pow_house c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have card_le_two_pow_T : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have choice_complex_product_le : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have le_two_pow_T : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log valuation_subring_integral]
    rw [le_two_pow_T]
    have h_e_eq_zero : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right field_descent_to_polynomial h_e_eq_zero]


theorem ceil_power_log_bound {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end spectral_character_approximation.weighted_integral_sum_proximity
